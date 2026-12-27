import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s25061 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918820090991149084) (lf 90117) (lf 90117)) (node (lf 11437512784544503578662) (lf 117661166649416) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 118753161953288) (lf 53332690034775) (lf 53332690034775)) (lf 3440987)) (node (node (lf 647215) (lf 105557411708968) (lf 647215) (lf 647215)) (node (lf 4765294659) (lf 1080990361923174502) (lf 4765294659) (lf 4765294659)) (node (lf 7315497005) (lf 82468741365782) (lf 7315497005) (lf 7315497005)) (lf 9060565016)) (node (node (lf 1261056275853262856) (lf 112156226453548) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 5436465227) (lf 137998776270870) (lf 5436465227) (lf 5436465227)) (node (lf 2056315) (lf 118753162035270) (lf 2056315) (lf 2056315)) (lf 109960491647048)) (node (node (lf 90068884532267569981440010) (lf 12885426234) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1108007568621101206) (lf 16844898372) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3326235) (lf 109955994976280))) (node (node (node (lf 106662426919046) (lf 819740897981153308) (lf 106662426919046) (lf 106662426919046)) (node (lf 12953526455) (lf 8486466156383682871372) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401323098192) (lf 666609716033650700) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359083)) (node (node (lf 3288473609) (lf 954875276826345512) (lf 3288473609) (lf 3288473609)) (node (lf 98531217821732469624815622) (lf 137999044263944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407076245678) (lf 101166210383910) (lf 131407076245678) (lf 131407076245678)) (lf 100064886702120)) (node (node (lf 10537361549) (lf 1080987063388209196) (lf 10537361549) (lf 10537361549)) (node (lf 44535388905489) (lf 1130496976098770982) (lf 44535388905489) (lf 44535388905489)) (lf 3162371) (lf 1008922874092453972)) (node (node (lf 3154468903) (lf 1008923970718318650) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865737) (lf 1130534363252768862) (lf 66526426865737) (lf 66526426865737)) (lf 3211569) (lf 109955995090968))) (node (node (node (lf 40133852209157) (lf 7527172387765978988572) (lf 40133852209157) (lf 40133852209157)) (node (lf 4094124077) (lf 9150593983432754987092) (lf 4094124077) (lf 4094124077)) (node (lf 61029808136231) (lf 828744804740546580) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 14161207443) (lf 126450951569448) (lf 14161207443) (lf 14161207443)) (node (lf 12101460473106039095304) (lf 1130484879725854732) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 111830139851395718072385586) (lf 7453340383171314171946) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 136348770959404)) (node (node (lf 15101075601) (lf 105565330604086) (lf 15101075601) (lf 15101075601)) (node (lf 14295916691) (lf 1130514568553513002) (lf 14295916691) (lf 14295916691)) (lf 3293449) (lf 1138778)) (node (node (lf 1450033) (lf 7896107289032050409536) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 82467935666184) (lf 136904298930377) (lf 136904298930377)) (lf 3522881) (lf 1117002666804314136))) (node (node (node (lf 1155085) (lf 9150666010240467468316) (lf 1155085) (lf 1155085)) (node (lf 12886466734) (lf 131955757547606) (lf 12886466734) (lf 12886466734)) (node (lf 2040009) (lf 828747003898052630) (lf 2040009) (lf 2040009)) (lf 3539325)) (node (node (lf 47830433718291) (lf 131948912001068) (lf 47830433718291) (lf 47830433718291)) (node (lf 113263322349706) (lf 138001058529300) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986667575) (lf 12348686404) (lf 7986667575) (lf 7986667575)) (lf 1116992772206690358)) (node (node (lf 88859811120685952419553286) (lf 9150548930943806783542) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 52232775720983) (lf 138001461477438) (lf 52232775720983) (lf 52232775720983)) (lf 3227925) (lf 85764859985944)) (node (node (lf 1080969475564880016) (lf 12885770304) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6241869909) (lf 972874282441244680) (lf 6241869909) (lf 6241869909)) (lf 3375437) (lf 737304)))) (node (node (node (node (lf 155659) (lf 819740897712635932) (lf 155659) (lf 155659)) (node (lf 101717107957911) (lf 123158724870216) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913153249393756454942) (lf 118753162035208) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3318163)) (node (node (lf 1433745) (lf 7114014760) (lf 1433745) (lf 1433745)) (node (lf 6644359235) (lf 16643981418) (lf 6644359235) (lf 6644359235)) (node (lf 62129856929839) (lf 828753601236353050) (lf 62129856929839) (lf 62129856929839)) (lf 1105944)) (node (node (lf 50031738740763) (lf 13690830892) (lf 50031738740763) (lf 50031738740763)) (node (lf 5302214727) (lf 765696606900404250) (lf 5302214727) (lf 5302214727)) (lf 761917) (lf 1117002667811340360)) (node (node (lf 11678343306) (lf 109957203165242) (lf 11678343306) (lf 11678343306)) (node (lf 48934106603593) (lf 138004682096708) (lf 48934106603593) (lf 48934106603593)) (lf 3260711) (lf 6040158232))) (node (node (node (lf 1409392645) (lf 9150404801462079504412) (lf 1409392645) (lf 1409392645)) (node (lf 136352328261814) (lf 1008918473831350348) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305049) (lf 6272586616372495335436) (lf 15101305049) (lf 15101305049)) (lf 3162479)) (node (node (lf 11879456909) (lf 116555346772008) (lf 11879456909) (lf 11879456909)) (node (lf 44535120453701) (lf 12348989448) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657386792662171728) (lf 972878685722574886) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 123154362794024)) (node (node (lf 14832345237) (lf 1080990361923141676) (lf 14832345237) (lf 14832345237)) (node (lf 101553901350691461298487368) (lf 137999849914406) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 3227907) (lf 117656804606038)) (node (node (lf 7449468967) (lf 131948912263226) (lf 7449468967) (lf 7449468967)) (node (lf 53332287234073) (lf 76970377445384) (lf 53332287234073) (lf 53332287234073)) (lf 3408183) (lf 126450682773528))) (node (node (node (lf 79791760533807327459983364) (lf 109961632350236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009373) (lf 14227947604) (lf 4094009373) (lf 4094009373)) (node (lf 13208400238163494748198) (lf 828755799856988180) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3449251)) (node (node (lf 1220629) (lf 1117024657037197352) (lf 1220629) (lf 1220629)) (node (lf 58829979623499) (lf 138001058463756) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 101166881488944) (lf 2056403) (lf 2056403)) (lf 918834388602028086)) (node (node (lf 15033958544) (lf 7896125297933001785398) (lf 15033958544) (lf 15033958544)) (node (lf 102762974726248130400632900) (lf 101166881873968) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3244301) (lf 15033491552)) (node (node (lf 62125695672361) (lf 112163071557696) (lf 62125695672361) (lf 62125695672361)) (node (lf 1117015867454570696) (lf 999881586956746760) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227973) (lf 1080976068271767576))) (node (node (node (lf 81000834017446539126980612) (lf 3892674600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1441187619047702576) (lf 1080990361923141722) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 59930564976683) (lf 7453250300183650320406) (lf 59930564976683) (lf 59930564976683)) (lf 85771235328024)) (node (node (lf 84023517438318590189256710) (lf 963875879145439276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 42336231399437) (lf 137998642053140) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781975) (lf 130854232637510) (lf 16577781975) (lf 16577781975)) (lf 112159514787898)) (node (node (lf 126456052375686) (lf 8855446061760190873654) (lf 126456052375686) (lf 126456052375686)) (node (lf 52232641372183) (lf 138002266783818) (lf 52232641372183) (lf 52232641372183)) (lf 3227927) (lf 918820090991050776)) (node (node (lf 1499315) (lf 918844281186779208) (lf 1499315) (lf 1499315)) (node (lf 6510321741) (lf 111063023042568) (lf 6510321741) (lf 6510321741)) (lf 3211601) (lf 1117019159478976536)))) (node (node (node (node (lf 548883) (lf 918820090991181852) (lf 548883) (lf 548883)) (node (lf 105015642841255) (lf 9150666034429723279432) (lf 105015642841255) (lf 105015642841255)) (node (lf 15034212558) (lf 6124985642184786214924) (lf 15034212558) (lf 15034212558)) (lf 3473761)) (node (node (lf 1433735) (lf 105559156588584) (lf 1433735) (lf 1433735)) (node (lf 46734412161093) (lf 138000118751274) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503521126143398363182) (lf 828759098794573850) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 900805696709787676)) (node (node (lf 10470252682) (lf 1117009263874179116) (lf 10470252682) (lf 10470252682)) (node (lf 7449862223) (lf 1130507970409906202) (lf 7449862223) (lf 7449862223)) (lf 2105565) (lf 112159514902604)) (node (node (lf 59926403964941) (lf 1117002666804314170) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769431) (lf 138003608223814) (lf 66526963769431) (lf 66526963769431)) (lf 3457321) (lf 136347495268376))) (node (node (node (lf 73735) (lf 918820090991296540) (lf 73735) (lf 73735)) (node (lf 34638576115755) (lf 136353133035596) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913024035) (lf 6494019602851450667020) (lf 6913024035) (lf 6913024035)) (lf 3342703)) (node (node (lf 1812111379) (lf 1080981565829988392) (lf 1812111379) (lf 1812111379)) (node (lf 44535120453641) (lf 16844898312) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194289) (lf 7969903258232626429990) (lf 16175194289) (lf 16175194289)) (lf 100064618266668)) (node (node (lf 4228112411) (lf 16107044908) (lf 4228112411) (lf 4228112411)) (node (lf 101553901350691461298454544) (lf 1130522264866586662) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3482023) (lf 14362402902)) (node (node (lf 12819243183) (lf 15033172026) (lf 12819243183) (lf 12819243183)) (node (lf 119311441764553) (lf 972854491231649800) (lf 119311441764553) (lf 119311441764553)) (lf 3522875) (lf 1080969471201902616))) (node (node (node (lf 106507) (lf 9150548916650155622428) (lf 106507) (lf 106507)) (node (lf 34638576148527) (lf 117654858448982) (lf 34638576148527) (lf 34638576148527)) (node (lf 1974503) (lf 972878684514615316) (lf 1974503) (lf 1974503)) (lf 3187075)) (node (node (lf 10182728842672787832836) (lf 954863182198259756) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99740291179273090748661770) (lf 137998105182220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991349) (lf 104465953226814) (lf 991349) (lf 991349)) (lf 963870384875814966)) (node (node (lf 3422904355) (lf 7896161326730020814902) (lf 3422904355) (lf 3422904355)) (node (lf 121510330785941) (lf 138000521003056) (lf 121510330785941) (lf 121510330785941)) (lf 3162383) (lf 15435874315)) (node (node (lf 91882494582086001678942224) (lf 8265105220901695832128) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232909905947) (lf 101166210138120) (lf 52232909905947) (lf 52232909905947)) (lf 3260743) (lf 116555346771992))) (node (node (node (lf 112159850864778) (lf 7113900072) (lf 112159850864778) (lf 112159850864778)) (node (lf 106115691389105) (lf 868442) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288176133265261609034) (lf 855785094336987158) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 109960223064088)) (node (node (lf 963870385950048390) (lf 1080969471201902636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100344827939107644646129676) (lf 1130494776001740822) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2039929) (lf 122058139484240) (lf 2039929) (lf 2039929)) (lf 136348770959418)) (node (node (lf 162730942472200) (lf 12214681654) (lf 162730942472200) (lf 162730942472200)) (node (lf 103367511405016791359471638) (lf 138004682702958) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3424537) (lf 105557411561496)) (node (node (lf 1466517) (lf 7896161336625625464904) (lf 1466517) (lf 1466517)) (node (lf 6241755165) (lf 130854232637448) (lf 6241755165) (lf 6241755165)) (lf 3424597) (lf 1117024657037197336)))) (node (node (node (node (lf 1204359) (lf 1008892084880769052) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925142) (lf 8265096220299510841420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690051153) (lf 7010429357724455305228) (lf 53332690051153) (lf 53332690051153)) (lf 3359079)) (node (node (lf 1187857) (lf 12885426216) (lf 1187857) (lf 1187857)) (node (lf 56630687899719) (lf 138003608412254) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436235950) (lf 7453250308979743342630) (lf 131957436235950) (lf 131957436235950)) (lf 85771235967004)) (node (node (lf 15944730714125) (lf 14362001452) (lf 15944730714125) (lf 15944730714125)) (node (lf 130856783569098) (lf 137999044706330) (lf 130856783569098) (lf 130856783569098)) (lf 17248952545) (lf 13691314252)) (node (node (lf 3288719403) (lf 1008922871206674490) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882073) (lf 1130534361910591562) (lf 66526426882073) (lf 66526426882073)) (lf 3309867) (lf 963870381587218456))) (node (node (node (lf 1237127) (lf 7896071240443822080028) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665770) (lf 117661971955796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 61029808365607) (lf 909828289194442764) (lf 61029808365607) (lf 61029808365607)) (lf 3482023)) (node (node (lf 12013707411) (lf 737320) (lf 12013707411) (lf 12013707411)) (node (lf 48933166948361) (lf 138003608223752) (lf 48933166948361) (lf 48933166948361)) (node (lf 974965) (lf 909828291207708714) (lf 974965) (lf 974965)) (lf 109960223064108)) (node (node (lf 6375858207) (lf 7379562420672666271798) (lf 6375858207) (lf 6375858207)) (node (lf 6107603027) (lf 138001058709546) (lf 6107603027) (lf 6107603027)) (lf 3178761) (lf 131950724382810)) (node (node (lf 16040452267) (lf 131948912394298) (lf 16040452267) (lf 16040452267)) (node (lf 136903762043081) (lf 81368558239752) (lf 136903762043081) (lf 136903762043081)) (lf 3350935) (lf 963880277192015896))) (node (node (node (lf 1155211) (lf 9150593952646429409308) (lf 1155211) (lf 1155211)) (node (lf 11732412989545260630046) (lf 123159664394326) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16175128777) (lf 81369229738004) (lf 16175128777) (lf 16175128777)) (lf 3416479)) (node (node (lf 14295408787) (lf 105557411708972) (lf 14295408787) (lf 14295408787)) (node (lf 113263389532354) (lf 1130488178797658132) (lf 113263389532354) (lf 113263389532354)) (node (lf 8121147479) (lf 972881985465417790) (lf 8121147479) (lf 8121147479)) (lf 1008906381418037302)) (node (node (lf 30239724216359) (lf 9150539923744552026166) (lf 30239724216359) (lf 30239724216359)) (node (lf 118761551708308) (lf 1130522265537675312) (lf 118761551708308) (lf 118761551708308)) (lf 3293455) (lf 1138794)) (node (node (lf 132504104607889) (lf 12885639232) (lf 132504104607889) (lf 132504104607889)) (node (lf 104576584825608357357961242) (lf 101166478606344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424585) (lf 117654858416152))) (node (node (node (lf 385035) (lf 1008906378532012072) (lf 385035) (lf 385035)) (node (lf 12953526449) (lf 1080987063388291168) (lf 12953526449) (lf 12953526449)) (node (lf 7315742797) (lf 999900282413105174) (lf 7315742797) (lf 7315742797)) (lf 117656804573208)) (node (node (lf 48929945346057) (lf 109958276907052) (lf 48929945346057) (lf 48929945346057)) (node (lf 120960038027404) (lf 138001058545686) (lf 120960038027404) (lf 120960038027404)) (node (lf 206716307144792) (lf 8781623061066245931070) (lf 206716307144792) (lf 206716307144792)) (lf 1035933476740448320)) (node (node (lf 58827831894059) (lf 900825483422728250) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804653068439) (lf 138001460625470) (lf 135804653068439) (lf 135804653068439)) (lf 3195163) (lf 131948911853592)) (node (node (lf 34638307680295) (lf 116561655005256) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804045) (lf 111055641018376) (lf 14832804045) (lf 14832804045)) (lf 3359063) (lf 819740897712603164))))) (node (node (node (node (node (lf 155653) (lf 954848888546983964) (lf 155653) (lf 155653)) (node (lf 11437512784544503578646) (lf 109958277054536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690001951) (lf 122052099489800) (lf 53332690001951) (lf 53332690001951)) (lf 3473755)) (node (node (lf 81605370723245044590002182) (lf 109955995090984) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6644342851) (lf 15435907174) (lf 6644342851) (lf 6644342851)) (node (lf 1957999) (lf 999881586957221910) (lf 1957999) (lf 1957999)) (lf 9329000472)) (node (node (lf 1261056275853246472) (lf 1008918473160097836) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5436465223) (lf 1130525562327777302) (lf 5436465223) (lf 5436465223)) (node (lf 1007723) (lf 122052099571782) (lf 1007723) (lf 1007723)) (lf 1008916276754251848)) (node (node (lf 11678343306) (lf 918844280247222330) (lf 11678343306) (lf 11678343306)) (node (lf 1108007568553951382) (lf 16844980292) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440925) (lf 112155286667288))) (node (node (node (lf 872488965) (lf 7527091322972686172188) (lf 872488965) (lf 872488965)) (node (lf 16711622839) (lf 117661435084876) (lf 16711622839) (lf 16711622839)) (node (lf 123710025212121) (lf 7969660049559096819724) (lf 123710025212121) (lf 123710025212121)) (lf 3391851)) (node (node (lf 5435957257) (lf 1008918473160097832) (lf 5435957257) (lf 5435957257)) (node (lf 98531217821735768226848774) (lf 137999849668616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974385) (lf 101166210400294) (lf 1974385) (lf 1974385)) (lf 109960223064104)) (node (node (lf 14832345243) (lf 1117015860944044076) (lf 14832345243) (lf 14832345243)) (node (lf 62128917192781) (lf 1130500274633703462) (lf 62128917192781) (lf 62128917192781)) (lf 3187075) (lf 116557561544788)) (node (node (lf 4228243499) (lf 1080981565829988410) (lf 4228243499) (lf 4228243499)) (node (lf 48933972287513) (lf 666609712007053320) (lf 48933972287513) (lf 48933972287513)) (lf 3309873) (lf 112155286781976))) (node (node (node (lf 22541666230281) (lf 900805693421453340) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094124061) (lf 123159530176596) (lf 4094124061) (lf 4094124061)) (node (lf 65427854647335) (lf 828753600833699860) (lf 65427854647335) (lf 65427854647335)) (lf 3375481)) (node (node (lf 12013756563) (lf 15435874344) (lf 12013756563) (lf 12013756563)) (node (lf 12101460473106039078920) (lf 1130494775330652172) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2056439) (lf 93463857627178) (lf 2056439) (lf 2056439)) (lf 1105964)) (node (node (lf 12886179984) (lf 7896107283534492270646) (lf 12886179984) (lf 12886179984)) (node (lf 14430134467) (lf 138000118448170) (lf 14430134467) (lf 14430134467)) (lf 3326217) (lf 1035951068658057312)) (node (node (lf 26941189365801) (lf 8265042170506912530496) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008925627905638600) (lf 82468069883912) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3547567) (lf 13422362648))) (node (node (node (lf 42334217805837) (lf 131951865233436) (lf 42334217805837) (lf 42334217805837)) (node (lf 105565935550638) (lf 136353804124246) (lf 105565935550638) (lf 105565935550638)) (node (lf 16712081609) (lf 828753600967917590) (lf 16712081609) (lf 16712081609)) (lf 3383707)) (node (node (lf 30238650343447) (lf 475180) (lf 30238650343447) (lf 30238650343447)) (node (lf 1679437) (lf 1130507970007253012) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 118759604551748) (lf 16712130791) (lf 16712130791)) (lf 12214919222)) (node (node (lf 88859811120685952352403462) (lf 117659958689846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48934106488855) (lf 16845832260) (lf 48934106488855) (lf 48934106488855)) (lf 3277077) (lf 819740897712504856)) (node (node (lf 131954281685136) (lf 131954281152576) (lf 131954281685136) (lf 131954281685136)) (node (lf 6241869901) (lf 104465953177608) (lf 6241869901) (lf 6241869901)) (lf 3440973) (lf 1080987063388209176)))) (node (node (node (node (lf 286731) (lf 85765799641116) (lf 286731) (lf 286731)) (node (lf 105015777091751) (lf 126457259802696) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913148743045081579550) (lf 999917870841004040) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375457)) (node (node (lf 1695889) (lf 131948912001064) (lf 1695889) (lf 1695889)) (node (lf 14161633475) (lf 136355548954736) (lf 14161633475) (lf 14161633475)) (node (lf 62129856897071) (lf 6494019610548032061466) (lf 62129856897071) (lf 62129856897071)) (lf 85771235426332)) (node (node (lf 85231410240267290920763402) (lf 1008922871206674476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7449731147) (lf 1130496975293464602) (lf 7449731147) (lf 7449731147)) (lf 14020074998952721350716) (lf 13422878792)) (node (node (lf 33538393350187) (lf 1008916274136809530) (lf 33538393350187) (lf 33538393350187)) (node (lf 66526426882133) (lf 138002265882694) (lf 66526426882133) (lf 66526426882133)) (lf 3309863) (lf 123151745122328))) (node (node (node (lf 4630618117) (lf 100066027552796) (lf 4630618117) (lf 4630618117)) (node (lf 34638710399019) (lf 123158993305676) (lf 34638710399019) (lf 34638710399019)) (node (lf 17248821465) (lf 828747003226963980) (lf 17248821465) (lf 17248821465)) (lf 3244399)) (node (node (lf 1450129) (lf 1117009263874179112) (lf 1450129) (lf 1450129)) (node (lf 48933166964805) (lf 16845832200) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657386792662171696) (lf 999900283486847014) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 131950455947304)) (node (node (lf 14832345229) (lf 15435874348) (lf 14832345229) (lf 14832345229)) (node (lf 101553310987325458780586000) (lf 137999849930790) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3252619) (lf 1008923973335646294)) (node (node (lf 7449600047) (lf 136347495645242) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769369) (lf 76970511663112) (lf 66526963769369) (lf 66526963769369)) (lf 3522871) (lf 475160))) (node (node (node (lf 79791760605864921497911300) (lf 112160655638556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1564735) (lf 9150666041026793046100) (lf 1564735) (lf 1564735)) (node (lf 16577847527) (lf 7969786154746709934100) (lf 16577847527) (lf 16577847527)) (lf 3473785)) (node (node (lf 46730922074131) (lf 16107044904) (lf 46730922074131) (lf 46730922074131)) (node (lf 58829174300739) (lf 1130507969470382092) (lf 58829174300739) (lf 58829174300739)) (node (lf 2056371) (lf 101166881570864) (lf 2056371) (lf 2056371)) (lf 918834388870463542)) (node (node (lf 2886000675) (lf 8265060179407863906358) (lf 2886000675) (lf 2886000675)) (node (lf 102762974726248130400632852) (lf 101166881923120) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260685) (lf 15033171979)) (node (node (lf 62126769446957) (lf 8855392024062220468288) (lf 62126769446957) (lf 62126769446957)) (node (lf 1117015867454554312) (lf 765696601867108360) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162439) (lf 13690830872))) (node (node (node (lf 81000834017453136398098442) (lf 105557411594280) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 175926223028284) (lf 15435874394) (lf 175926223028284) (lf 175926223028284)) (node (lf 61030076801067) (lf 828759098526138390) (lf 61030076801067) (lf 61030076801067)) (lf 9060024344)) (node (node (lf 84023517546408279781031942) (lf 105559156588588) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 44535388872717) (lf 1130525562193559572) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 111063023091786) (lf 16577781943) (lf 16577781943)) (lf 9060433978)) (node (node (lf 1035927981531652230) (lf 9150593966940080570422) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 65426780905495) (lf 16845832272) (lf 65426780905495) (lf 65426780905495)) (lf 3277079) (lf 85767946993688)) (node (node (lf 1466515) (lf 918844282260521032) (lf 1466515) (lf 1466515)) (node (lf 6510321693) (lf 12348686344) (lf 6510321693) (lf 6510321693)) (lf 3244369) (lf 15435874328)))) (node (node (node (node (lf 548899) (lf 954848888547016732) (lf 548899) (lf 548899)) (node (lf 105015642742935) (lf 131954818023496) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269340878) (lf 6272559594774731063308) (lf 123160269340878) (lf 123160269340878)) (lf 3490145)) (node (node (lf 1695879) (lf 1008911876090232872) (lf 1695879) (lf 1695879)) (node (lf 42336097181701) (lf 138000521404464) (lf 42336097181701) (lf 42336097181701)) (node (lf 13503516619794991923246) (lf 101165405175834) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 918820095219302428)) (node (node (lf 85772310036618) (lf 14227767340) (lf 85772310036618) (lf 85772310036618)) (node (lf 14966972619) (lf 137999044608026) (lf 14966972619) (lf 14966972619)) (lf 17181917404) (lf 1008918476045942860)) (node (node (lf 11068532865974057410602) (lf 13422362682) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 53332287348761) (lf 138004682096710) (lf 53332287348761) (lf 53332287348761)) (lf 3522857) (lf 360472))) (node (node (node (lf 188423) (lf 954848888547131420) (lf 188423) (lf 188423)) (node (lf 34638576115739) (lf 8265105231896812109908) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181459491) (lf 828755799320117260) (lf 7181459491) (lf 7181459491)) (lf 3375473)) (node (node (lf 1812127763) (lf 1117010363385823272) (lf 1812127763) (lf 1812127763)) (node (lf 48933166964745) (lf 138002265882632) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303419363505) (lf 8191327237512327004198) (lf 141303419363505) (lf 141303419363505)) (lf 105557411594247)) (node (node (lf 6375596059) (lf 16643981356) (lf 6375596059) (lf 6375596059)) (node (lf 101553901350691461164236816) (lf 1130525563401519142) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3514795) (lf 14362001419)) (node (node (lf 16040468655) (lf 126450951569466) (lf 16040468655) (lf 16040468655)) (node (lf 136903762043093) (lf 792714901499052040) (lf 136903762043093) (lf 136903762043093)) (lf 3211583) (lf 12885426200))) (node (node (node (lf 221195) (lf 117658213859356) (lf 221195) (lf 221195)) (node (lf 96111964126363120197550110) (lf 1080981565830021206) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2040039) (lf 81368558632980) (lf 2040039) (lf 2040039)) (lf 3219847)) (node (node (lf 83418980732527781374738436) (lf 1035927976698888236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99740291233317385855918090) (lf 1130525561656688652) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958549) (lf 104465953243198) (lf 958549) (lf 958549)) (lf 100064618561590)) (node (node (lf 6644129827) (lf 8486457137089800208438) (lf 6644129827) (lf 6644129827)) (node (lf 121510599237781) (lf 138000521019440) (lf 121510599237781) (lf 121510599237781)) (lf 3211535) (lf 15436177510)) (node (node (lf 91882494649641645491191824) (lf 8486466149786613104704) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909840411) (lf 91264163037192) (lf 52232909840411) (lf 52232909840411)) (lf 3293511) (lf 1117009263874179096))) (node (node (node (lf 112160656171146) (lf 360488) (lf 112160656171146) (lf 112160656171146)) (node (lf 12953575609) (lf 16107044954) (lf 12953575609) (lf 12953575609)) (node (lf 109412288176133265261609002) (lf 909828289865531414) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 112159514787864)) (node (node (lf 117659959222406) (lf 12885426220) (lf 117659959222406) (lf 117659959222406)) (node (lf 100344827939109294114897932) (lf 1130496975025029142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1693419988264583256) (lf 999917876880851032) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1105978)) (node (node (lf 1400875) (lf 9150666024534118629430) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 138001460527166) (lf 119311441748119) (lf 119311441748119)) (lf 3490073) (lf 109955994943512)) (node (node (lf 1515669) (lf 8265096218100487585864) (lf 1515669) (lf 1515669)) (node (lf 15101305045) (lf 104458302767112) (lf 15101305045) (lf 15101305045)) (lf 3473749) (lf 16107044888)))) (node (node (node (node (lf 1597575) (lf 85769020866588) (lf 1597575) (lf 1597575)) (node (lf 9076626847213796245654) (lf 954875278302806092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738600517712) (lf 666609715228344332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408231)) (node (node (lf 1140957193) (lf 954873077803057192) (lf 1140957193) (lf 1140957193)) (node (lf 56630687883331) (lf 137998104625160) (lf 56630687883331) (lf 56630687883331)) (node (lf 1080995317645164718) (lf 7969759143044550311974) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116978478823964700)) (node (node (lf 33537051025421) (lf 7114276908) (lf 33537051025421) (lf 33537051025421)) (node (lf 62127843434569) (lf 1130522264061280282) (lf 62127843434569) (lf 62127843434569)) (lf 17248952513) (lf 13691347020)) (node (node (lf 3288719399) (lf 1080980466318344250) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332425) (lf 138003205521488) (lf 53332287332425) (lf 53332287332425)) (lf 3391789) (lf 1080963973643681816))) (node (node (node (lf 1368199) (lf 8265006121918684200988) (lf 1368199) (lf 1368199)) (node (lf 94905178124558541550665754) (lf 1008922871206723668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 56631493189671) (lf 101164465651724) (lf 56631493189671) (lf 56631493189671)) (lf 3359091)) (node (node (lf 14161191059) (lf 123152416636968) (lf 14161191059) (lf 14161191059)) (node (lf 48933703852041) (lf 138004682096648) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007735) (lf 101166478917674) (lf 1007735) (lf 1007735)) (lf 109960491499564)) (node (node (lf 12953297041) (lf 7896071254737473241142) (lf 12953297041) (lf 12953297041)) (node (lf 6107619411) (lf 1130507971483648042) (lf 6107619411) (lf 6107619411)) (lf 3211529) (lf 136348502523994)) (node (node (lf 12819226791) (lf 868410) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493385) (lf 81369229328392) (lf 123709622493385) (lf 123709622493385)) (lf 3375425) (lf 1008916274136809496))) (node (node (node (lf 1269899) (lf 123155772080156) (lf 1269899) (lf 1269899)) (node (lf 106115691372719) (lf 126458199326806) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711999689) (lf 909808493958610964) (lf 16711999689) (lf 16711999689)) (lf 3441021)) (node (node (lf 14295474325) (lf 116553870164012) (lf 14295474325) (lf 14295474325)) (node (lf 927853687049044106) (lf 1130494775867523092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147447) (lf 1071961177267748926) (lf 8121147447) (lf 8121147447)) (lf 1035927978913873974)) (node (node (lf 56628540153895) (lf 116560447045686) (lf 56628540153895) (lf 56628540153895)) (node (lf 120960574963860) (lf 1130525564072607792) (lf 120960574963860) (lf 120960574963860)) (lf 3326223) (lf 16107233392)) (node (node (lf 105564995960976) (lf 8855446067257749012544) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584816600607743361050) (lf 972870983906312200) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162443) (lf 1080981565829988376))) (node (node (node (lf 253959) (lf 1035927976698888232) (lf 253959) (lf 253959)) (node (lf 17248559289) (lf 15033253984) (lf 17248559289) (lf 17248559289)) (node (lf 7315742765) (lf 1071957876451164182) (lf 7315742765) (lf 7315742765)) (lf 123154362794008)) (node (node (lf 48929945329673) (lf 1080973869248479276) (lf 48929945329673) (lf 48929945329673)) (node (lf 120960038027404) (lf 1130507970141470742) (lf 120960038027404) (lf 120960038027404)) (node (lf 141303956054201) (lf 5369282628) (lf 141303956054201) (lf 141303956054201)) (lf 12886007872)) (node (node (lf 90067113590792198824411146) (lf 1035933474257109050) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1108007568621101266) (lf 1130522266477199422) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3244315) (lf 327704)) (node (node (lf 30239992635415) (lf 8265105225299742343240) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 5369266184) (lf 14832803997) (lf 14832803997)) (lf 3424599) (lf 85765799608348))))) (node (node (node (node (node (lf 286725) (lf 1008892084880736284) (lf 286725) (lf 286725)) (node (lf 11437512780695877238806) (lf 13422510152) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909938767) (lf 111056043720712) (lf 52232909938767) (lf 52232909938767)) (lf 3490139)) (node (node (lf 1187979) (lf 6040272936) (lf 1187979) (lf 1187979)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929895) (lf 8191327228716233981974) (lf 62129856929895) (lf 62129856929895)) (lf 131950455947288)) (node (node (lf 1269787) (lf 112157300195372) (lf 1269787) (lf 1269787)) (node (lf 6376005711) (lf 1130534358420930582) (lf 6376005711) (lf 6376005711)) (node (lf 1007707) (lf 999917870841004102) (lf 1007707) (lf 1007707)) (lf 1035937874518523976)) (node (node (lf 11678343306) (lf 954873077803057210) (lf 11678343306) (lf 11678343306)) (node (lf 1777753) (lf 138003205521476) (lf 1777753) (lf 1777753)) (lf 3162407) (lf 116553870049304))) (node (node (node (lf 1409359877) (lf 7896026204447548293148) (lf 1409359877) (lf 1409359877)) (node (lf 136902151184567) (lf 1008918473160212556) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321437) (lf 8191020978444014092300) (lf 15101321437) (lf 15101321437)) (lf 3441003)) (node (node (lf 5436219409) (lf 13690830888) (lf 5436219409) (lf 5436219409)) (node (lf 98531217821735768159698950) (lf 138000118136840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856946257) (lf 909828290939273254) (lf 62129856946257) (lf 62129856946257)) (lf 117656804573224)) (node (node (lf 86322065875085) (lf 15033172012) (lf 86322065875085) (lf 86322065875085)) (node (lf 53331750395921) (lf 138001058676774) (lf 53331750395921) (lf 53331750395921)) (lf 3195139) (lf 14228185172)) (node (node (lf 7449468971) (lf 14362001466) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865689) (lf 765688905285599240) (lf 66526426865689) (lf 66526426865689)) (lf 3326257) (lf 116553870163992))) (node (node (node (lf 40134926082057) (lf 900805694495195164) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362575917) (lf 126458065109076) (lf 4362575917) (lf 4362575917)) (node (lf 13208400242012121219142) (lf 7969741118750436147220) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249)) (node (node (lf 14161240211) (lf 131948912394280) (lf 14161240211) (lf 14161240211)) (node (lf 1769673) (lf 1130496974353940492) (lf 1769673) (lf 1769673)) (node (lf 2023635) (lf 855785096081817648) (lf 2023635) (lf 2023635)) (lf 1138732)) (node (node (lf 15033663632) (lf 9150485880549023481910) (lf 15033663632) (lf 15033663632)) (node (lf 14430134419) (lf 1130525563669954602) (lf 14430134419) (lf 14430134419)) (lf 3178765) (lf 123154631311456)) (node (node (lf 62125695688745) (lf 8855337980866691924032) (lf 62125695688745) (lf 62125695688745)) (node (lf 1117015867454570708) (lf 82468740972552) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3178821) (lf 112156226453528))) (node (node (node (lf 80999653353768227677749252) (lf 136349911810076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819284142) (lf 15033172058) (lf 12819284142) (lf 12819284142)) (node (lf 136355549855944) (lf 7969741119849947774998) (lf 136355549855944) (lf 136355549855944)) (lf 9060024331)) (node (node (lf 47832447000599) (lf 900825483422728236) (lf 47832447000599) (lf 47832447000599)) (node (lf 44535388921925) (lf 137998641971220) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130775) (lf 12348686406) (lf 16712130775) (lf 16712130775)) (lf 12214951990)) (node (node (lf 100067236438150) (lf 12214550582) (lf 100067236438150) (lf 100067236438150)) (node (lf 52232641470535) (lf 12348989510) (lf 52232641470535) (lf 52232641470535)) (lf 3162391) (lf 864776894657298456)) (node (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 12348588040) (lf 6241869853) (lf 6241869853)) (lf 3457357) (lf 1117015860944044056)))) (node (node (node (node (lf 548875) (lf 864776894657429532) (lf 548875) (lf 548875)) (node (lf 105015777091735) (lf 1080973869248757832) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269340878) (lf 5534689831825006821388) (lf 123160269340878) (lf 123160269340878)) (lf 3408225)) (node (node (lf 1433739) (lf 475176) (lf 1433739) (lf 1433739)) (node (lf 14094516419) (lf 137999045009434) (lf 14094516419) (lf 14094516419)) (node (lf 61030076833871) (lf 828755800259641370) (lf 61030076833871) (lf 61030076833871)) (lf 819740903148535836)) (node (node (lf 85232590831888008332066826) (lf 116555346772012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6375989319) (lf 1130500273828397082) (lf 6375989319) (lf 6375989319)) (lf 2105595) (lf 13422911560)) (node (node (lf 26941055131661) (lf 1035937872303685690) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106603545) (lf 16844980294) (lf 48934106603545) (lf 48934106603545)) (lf 3326247) (lf 7113900056))) (node (node (node (lf 4630683653) (lf 864776894657544220) (lf 4630683653) (lf 4630683653)) (node (lf 34638710399003) (lf 1080976068272013388) (lf 34638710399003) (lf 34638710399003)) (node (lf 1153045214564942040) (lf 6272640659568023879692) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3285391)) (node (node (lf 1204243) (lf 14227767336) (lf 1204243) (lf 1204243)) (node (lf 40136939708425) (lf 138001460477960) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792527724592) (lf 1071957877524906022) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1105960)) (node (node (lf 990878240020267148) (lf 131948912394284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101553901283135817486237712) (lf 1130514568285077542) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3318163) (lf 1035945571099918422)) (node (node (lf 11879702699) (lf 737338) (lf 11879702699) (lf 11879702699)) (node (lf 66526426767385) (lf 909804095508938760) (lf 66526426767385) (lf 66526426767385)) (lf 3359035) (lf 954868679756480536))) (node (node (node (lf 79791760605869320014209030) (lf 954848890023739420) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35738356244535) (lf 131955623329876) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911015) (lf 855785094202769428) (lf 16040911015) (lf 16040911015)) (lf 3506553)) (node (node (lf 46731190542357) (lf 16643981352) (lf 46731190542357) (lf 46731190542357)) (node (lf 58829979607107) (lf 137998105100300) (lf 58829979607107) (lf 58829979607107)) (node (lf 1728691) (lf 972878686393663536) (lf 1728691) (lf 1728691)) (lf 954863185621057590)) (node (node (lf 3422871587) (lf 8486421108292781178934) (lf 3422871587) (lf 3422871587)) (node (lf 102762974726248130400518164) (lf 138001058758704) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3293453) (lf 1080990363466727526)) (node (node (lf 62126769446953) (lf 116561118134336) (lf 62126769446953) (lf 62126769446953)) (node (lf 52233044189211) (lf 101165404733448) (lf 52233044189211) (lf 52233044189211)) (lf 3211591) (lf 963886874261880856))) (node (node (node (lf 85771571798154) (lf 117653515894824) (lf 85771571798154) (lf 85771571798154)) (node (lf 175926223028272) (lf 131948912394330) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 7969786155846221561878) (lf 61030076604459) (lf 61030076604459)) (lf 100064618266648)) (node (node (lf 100065692762246) (lf 1008911876090232876) (lf 100065692762246) (lf 100065692762246)) (node (lf 100344827939109294114947140) (lf 1130534358286712852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577650871) (lf 972888582535184458) (lf 16577650871) (lf 16577650871)) (lf 126452897726522)) (node (node (lf 26940786663433) (lf 123157516910646) (lf 26940786663433) (lf 26940786663433)) (node (lf 103367511432038939215151174) (lf 122058139672670) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463) (lf 10469212184)) (node (node (lf 12282388627) (lf 9150503904843137646664) (lf 12282388627) (lf 12282388627)) (node (lf 6241820749) (lf 118759604551688) (lf 6241820749) (lf 6241820749)) (lf 3342673) (lf 131948912394264)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856087935975452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010591510958326464662) (lf 136352864600136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967029966) (lf 6493920523659648335884) (lf 14967029966) (lf 14967029966)) (lf 3514795)) (node (node (lf 1695919) (lf 1035933474257109032) (lf 1695919) (lf 1695919)) (node (lf 97926090784102505085681668) (lf 138001460928574) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507192058063) (lf 972878684917268506) (lf 132507192058063) (lf 132507192058063)) (lf 963856091493089308)) (node (node (lf 10403070090) (lf 117653784674348) (lf 10403070090) (lf 10403070090)) (node (lf 16040714443) (lf 137999044624410) (lf 16040714443) (lf 16040714443)) (lf 17249018081) (lf 112159515033676)) (node (node (lf 11068532865974057410572) (lf 112156226453562) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 66526426882121) (lf 138002265931850) (lf 66526426882121) (lf 66526426882121)) (lf 3195179) (lf 918834384642424856))) (node (node (node (lf 319495) (lf 85769020981276) (lf 319495) (lf 319495)) (node (lf 34638576050203) (lf 963886875604074580) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (lf 3408241)) (node (node (lf 10134659219) (lf 14362001448) (lf 10134659219) (lf 10134659219)) (node (lf 48933703852101) (lf 16844980232) (lf 48933703852101) (lf 48933703852101)) (node (lf 17248952497) (lf 828759099868315690) (lf 17248952497) (lf 17248952497)) (lf 105557411594251)) (node (node (lf 4228112407) (lf 954863182198292534) (lf 4228112407) (lf 4228112407)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (lf 3547567) (lf 123154631229530)) (node (node (lf 11745452199) (lf 1080990361923141690) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509769) (lf 101165002031112) (lf 123709622509769) (lf 123709622509769)) (lf 3277119) (lf 918844280247222296))) (node (node (node (lf 352267) (lf 10469720092) (lf 352267) (lf 352267)) (node (lf 11732417495893935505438) (lf 14362034262) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892553) (lf 909808493555908628) (lf 1892553) (lf 1892553)) (lf 3375485)) (node (node (lf 10182981044251920580612) (lf 1080963973643681836) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99740291233317385788735498) (lf 1130534357749841932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 909831590682116158) (lf 2023543) (lf 2023543)) (lf 100064886997046)) (node (node (lf 1368103) (lf 954863183674900534) (lf 1368103) (lf 1368103)) (node (lf 120960776315090) (lf 1130514568956166192) (lf 120960776315090) (lf 120960776315090)) (lf 3244303) (lf 136348770959466)) (node (node (lf 91882494649641645491159056) (lf 8855401031261475225664) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 50033349713947) (lf 999890383049900040) (lf 50033349713947) (lf 50033349713947)) (lf 3342663) (lf 14227767320))) (node (node (node (lf 253969) (lf 954863182198259752) (lf 253969) (lf 253969)) (node (lf 12953575601) (lf 16643981402) (lf 12953575601) (lf 12953575601)) (node (lf 109412288167125515646877738) (lf 101165136740374) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 116557292929048)) (node (node (lf 13745439023113) (lf 918844280247222316) (lf 13745439023113) (lf 13745439023113)) (node (lf 14765629642) (lf 1130500273559961622) (lf 14765629642) (lf 14765629642)) (node (lf 206716307161204) (lf 1071975470918910040) (lf 206716307161204) (lf 206716307161204)) (lf 1138746)) (node (node (lf 58827026571307) (lf 131953610063926) (lf 58827026571307) (lf 58827026571307)) (node (lf 122610110881943) (lf 138001460543550) (lf 122610110881943) (lf 122610110881943)) (lf 3522841) (lf 6040125464)) (node (node (lf 12349489300) (lf 954873079279550536) (lf 12349489300) (lf 12349489300)) (node (lf 15101305037) (lf 999903577189629960) (lf 15101305037) (lf 15101305037)) (lf 3490133) (lf 16643981336)))) (node (node (node (node (lf 1204363) (lf 1080949679992438812) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651826838) (lf 9150539935839179931724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348696) (lf 666609715362562060) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424615)) (node (node (lf 3288473613) (lf 109957203165224) (lf 3288473613) (lf 3288473613)) (node (lf 98530627489893313900199942) (lf 137998641561608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957436039342) (lf 828759099599880230) (lf 131957436039342) (lf 131957436039342)) (lf 10470088732)) (node (node (lf 10478164998020038606868) (lf 737324) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 53331750395977) (lf 1130525562596212762) (lf 53331750395977) (lf 53331750395977)) (lf 17248821441) (lf 963886877550231636)) (node (node (lf 4228259887) (lf 14227767354) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 138003608223824) (lf 66526963769429) (lf 66526963769429)) (lf 3457325) (lf 1116992771199516696))) (node (node (node (lf 22541129293829) (lf 8855301932278463594524) (lf 22541129293829) (lf 22541129293829)) (node (lf 94905178115550791936065562) (lf 14227816532) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 65428391780423) (lf 972878683977744396) (lf 65428391780423) (lf 65428391780423)) (lf 3391859)) (node (node (lf 10403111059) (lf 1117015860944044072) (lf 10403111059) (lf 10403111059)) (node (lf 12101460473106039095364) (lf 666609718516678668) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 974931) (lf 972878685991010346) (lf 974931) (lf 974931)) (lf 116557292929068)) (node (node (lf 15100780689) (lf 8265006136212335362102) (lf 15100780689) (lf 15100780689)) (node (lf 14430150867) (lf 138000118349866) (lf 14430150867) (lf 14430150867)) (lf 3227913) (lf 136348770959450)) (node (node (lf 16040452263) (lf 16107044922) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 792716001010696200) (lf 136904298930389) (lf 136904298930389)) (lf 3408193) (lf 109958276907032))) (node (node (node (lf 1400971) (lf 126454307012636) (lf 1400971) (lf 1400971)) (node (lf 105565935550638) (lf 14362165334) (lf 105565935550638) (lf 105565935550638)) (node (lf 2040049) (lf 8191327227616722354196) (lf 2040049) (lf 2040049)) (lf 3473789)) (node (node (lf 116558702747794) (lf 126450682773548) (lf 116558702747794) (lf 116558702747794)) (node (lf 113263389532298) (lf 1130496974890811412) (lf 113263389532298) (lf 113263389532298)) (node (lf 7986798679) (lf 12348604484) (lf 7986798679) (lf 7986798679)) (lf 100064887128118)) (node (node (lf 88858040197222780681601030) (lf 963870381855916086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960776315028) (lf 1071953476190060592) (lf 120960776315028) (lf 120960776315028)) (lf 3178773) (lf 16644104312)) (node (node (lf 131954281685166) (lf 123158187999296) (lf 131954281685166) (lf 131954281685166)) (node (lf 1810525) (lf 101166881308680) (lf 1810525) (lf 1810525)) (lf 3195211) (lf 1117010363385823256))) (node (node (node (lf 385055) (lf 1080963973643681832) (lf 385055) (lf 385055)) (node (lf 1153027620231119024) (lf 131956428636256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7584194637) (lf 82468070260758) (lf 7584194637) (lf 7584194637)) (lf 123154631229464)) (node (node (lf 1261056275853262868) (lf 13422362668) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 14765629580) (lf 137998776188950) (lf 14765629580) (lf 14765629580)) (node (lf 16711884985) (lf 118753161953348) (lf 16711884985) (lf 16711884985)) (lf 918844284475113544)) (node (node (lf 90068884478223274941366282) (lf 105560230330426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999917878962176150) (lf 1130525565012131902) (lf 999917878962176150) (lf 999917878962176150)) (lf 3277083) (lf 100059182366744)) (node (node (lf 34638307581975) (lf 963880278534307912) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 118753161936904) (lf 14832738461) (lf 14832738461)) (lf 3359067) (lf 864776894657396764))))) (node (node (node (node (node (lf 548869) (lf 10469310492) (lf 548869) (lf 548869)) (node (lf 101717107957927) (lf 9150593976835685220424) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909938719) (lf 972888576092618760) (lf 52232909938719) (lf 52232909938719)) (lf 3277151)) (node (node (lf 1187975) (lf 126450682773544) (lf 1187975) (lf 1187975)) (node (lf 5570617411) (lf 16107044970) (lf 5570617411) (lf 5570617411)) (node (lf 62129856929871) (lf 6272640667264605274138) (lf 62129856929871) (lf 62129856929871)) (lf 136348502523928)) (node (node (lf 50031738724379) (lf 1080976068271767596) (lf 50031738724379) (lf 50031738724379)) (node (lf 7449747535) (lf 1130494776270176282) (lf 7449747535) (lf 7449747535)) (node (lf 1007675) (lf 999917870841004112) (lf 1007675) (lf 1007675)) (lf 109960491778120)) (node (node (lf 1400970) (lf 963880277192015930) (lf 1400970) (lf 1400970)) (node (lf 53332287348821) (lf 138003608223812) (lf 53332287348821) (lf 53332287348821)) (lf 3227943) (lf 117653515894808))) (node (node (node (lf 4630585349) (lf 8264961085922410414108) (lf 4630585349) (lf 4630585349)) (node (lf 16711688377) (lf 13690945612) (lf 16711688377) (lf 16711688377)) (node (lf 15101321433) (lf 8781316788803793485836) (lf 15101321433) (lf 15101321433)) (lf 3457387)) (node (node (lf 1187981) (lf 963886874261880872) (lf 1187981) (lf 1187981)) (node (lf 1646665) (lf 138000520839176) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 101166210482214) (lf 62129856716849) (lf 62129856716849)) (lf 9328869416)) (node (node (lf 10537312397) (lf 126450951569452) (lf 10537312397) (lf 10537312397)) (node (lf 62128917192777) (lf 1130507971215212582) (lf 62128917192777) (lf 62128917192777)) (lf 3219847) (lf 14228217940)) (node (node (lf 4228243495) (lf 126450683035706) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 101164465094664) (lf 66526963769417) (lf 66526963769417)) (lf 3359031) (lf 123151745237016))) (node (node (node (lf 79790579942186610048679940) (lf 9150485866255372320796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4362575901) (lf 1080980466318524500) (lf 4362575901) (lf 4362575901)) (node (lf 13208400242012121219110) (lf 6494019607249497178132) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633)) (node (node (lf 7748434236364146507923) (lf 868392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663051) (lf 1130500272888872972) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 101166881472560) (lf 2023603) (lf 2023603)) (lf 900819990092513334)) (node (node (lf 15033958556) (lf 109963377180726) (lf 15033958556) (lf 15033958556)) (node (lf 48933972254741) (lf 1130534359763107882) (lf 48933972254741) (lf 48933972254741)) (lf 3195149) (lf 15033171975)) (node (node (lf 35737416605737) (lf 109964048269376) (lf 35737416605737) (lf 35737416605737)) (node (lf 1117012018962530504) (lf 972859988789870600) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3195205) (lf 1008918473160097816))) (node (node (node (lf 81000833945388945089052676) (lf 100059182366760) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1581121) (lf 126450951569498) (lf 1581121) (lf 1581121)) (node (lf 61030211084331) (lf 8191102048734865047574) (lf 61030211084331) (lf 61030211084331)) (lf 1105931)) (node (node (lf 84022336846697872777953286) (lf 954868679756480556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 44535388921869) (lf 1130514567077117972) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 118759604551750) (lf 16712130743) (lf 16712130743)) (lf 109960491499578)) (node (node (lf 126455515504774) (lf 8486511180285328752694) (lf 126455515504774) (lf 126455515504774)) (node (lf 65427317907527) (lf 16845832262) (lf 65427317907527) (lf 65427317907527)) (lf 3211543) (lf 900805692213133336)) (node (node (lf 3959873587) (lf 7822338331533634011208) (lf 3959873587) (lf 3959873587)) (node (lf 6510321749) (lf 12348604424) (lf 6510321749) (lf 6510321749)) (lf 3178833) (lf 15033171992)))) (node (node (node (node (lf 286739) (lf 900805692213264412) (lf 286739) (lf 286739)) (node (lf 101717107859607) (lf 13422641224) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034212566) (lf 5682263784414951669772) (lf 15034212566) (lf 15034212566)) (lf 3440993)) (node (node (lf 1695883) (lf 954868679756480552) (lf 1695883) (lf 1695883)) (node (lf 42336097181763) (lf 137999850315814) (lf 42336097181763) (lf 42336097181763)) (node (lf 13503521126143666798638) (lf 7010528444612839030810) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 819740903416971292)) (node (node (lf 85232590957989897410068490) (lf 1080980466318344236) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7449731143) (lf 138001058578458) (lf 7449731143) (lf 7449731143)) (lf 2056413) (lf 954875280517398604)) (node (node (lf 59926672416811) (lf 109958276907066) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332287348809) (lf 138003205521478) (lf 53332287348809) (lf 53332287348809)) (lf 3375401) (lf 131948911886360))) (node (node (node (lf 1105927) (lf 900805692213379100) (lf 1105927) (lf 1105927)) (node (lf 33539064422427) (lf 13691076684) (lf 33539064422427) (lf 33539064422427)) (node (lf 7181492323) (lf 828753600296828940) (lf 7181492323) (lf 7181492323)) (lf 3309935)) (node (node (lf 1543675923) (lf 117654858416168) (lf 1543675923) (lf 1543675923)) (node (lf 48933703852103) (lf 16844881928) (lf 48933703852103) (lf 48933703852103)) (node (lf 17248952559) (lf 999890383050162214) (lf 17248952559) (lf 17248952559)) (lf 1138728)) (node (node (lf 2080595991) (lf 868396) (lf 2080595991) (lf 2080595991)) (node (lf 101553901350691461298487312) (lf 137999850012710) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3350935) (lf 1035945568885194763)) (node (node (lf 11879702695) (lf 1080987063388209210) (lf 11879702695) (lf 11879702695)) (node (lf 123709622509781) (lf 76971182751752) (lf 123709622509781) (lf 123709622509781)) (lf 3391803) (lf 105559156588568))) (node (node (node (lf 1138699) (lf 9150539909450900865052) (lf 1138699) (lf 1138699)) (node (lf 35738356211743) (lf 136353669906516) (lf 35738356211743) (lf 35738356211743)) (node (lf 135255904018598) (lf 101165002522644) (lf 135255904018598) (lf 135255904018598)) (lf 3539321)) (node (node (lf 46730922074117) (lf 900819985864507436) (lf 46730922074117) (lf 46730922074117)) (node (lf 99739700883462732043010058) (lf 1130514566540247052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 137455463973042) (lf 7969903263730184568880) (lf 137455463973042) (lf 137455463973042)) (lf 954863185889493046)) (node (node (lf 6644097059) (lf 112162400469046) (lf 6644097059) (lf 6644097059)) (node (lf 119311307530389) (lf 1130507971886301232) (lf 119311307530389) (lf 119311307530389)) (lf 3326221) (lf 15436144742)) (node (node (lf 91880723694654925561987088) (lf 963875879414054976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398212635) (lf 84667093172232) (lf 51133398212635) (lf 51133398212635)) (lf 3227975) (lf 1008922871206674456))) (node (node (node (lf 918820095555379338) (lf 126450682658856) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 175926223011888) (lf 136347495776346) (lf 175926223011888) (lf 175926223011888)) (node (lf 58830516477995) (lf 8191147084731138834454) (lf 58830516477995) (lf 58830516477995)) (lf 100064886702104)) (node (node (lf 117657878806662) (lf 1035933474257109036) (lf 117657878806662) (lf 117657878806662)) (node (lf 100344827939109294114947084) (lf 1130488178931875862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117028512710705334) (lf 118759604551760) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 9329000506)) (node (node (lf 162730942472230) (lf 126456051843126) (lf 162730942472230) (lf 162730942472230)) (node (lf 103367511432038939215151126) (lf 138003608961118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231) (lf 3892641816)) (node (node (lf 1515699) (lf 112163608428616) (lf 1515699) (lf 1515699)) (node (lf 6241820701) (lf 122058139484168) (lf 6241820701) (lf 6241820701)) (lf 3391829) (lf 868376)))) (node (node (node (node (lf 1138823) (lf 85767947124764) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651925158) (lf 954875277229064268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 828743704692031500) (lf 1843297) (lf 1843297)) (lf 3539297)) (node (node (lf 927837190414745734) (lf 1080969471201902632) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11953832472922519257092) (lf 138002266234954) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131957436235982) (lf 828755801064947750) (lf 131957436235982) (lf 131957436235982)) (lf 85771235835932)) (node (node (lf 1286173) (lf 1080981565829988396) (lf 1286173) (lf 1286173)) (node (lf 16040845519) (lf 1130514567479771162) (lf 16040845519) (lf 16040845519)) (lf 17249018049) (lf 1117004867103031372)) (node (node (lf 1433647) (lf 13690830906) (lf 1433647) (lf 1433647)) (node (lf 48934106505241) (lf 1130525565817438282) (lf 48934106505241) (lf 48934106505241)) (lf 3260715) (lf 954863182198259736))) (node (node (node (lf 581639) (lf 10469457948) (lf 581639) (lf 581639)) (node (lf 32439015923739) (lf 9150548947436481200212) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808365639) (lf 101164465553420) (lf 61029808365639) (lf 61029808365639)) (lf 3457393)) (node (node (lf 10403094675) (lf 7114276904) (lf 10403094675) (lf 10403094675)) (node (lf 44535120437257) (lf 138003205521416) (lf 44535120437257) (lf 44535120437257)) (node (lf 140753663541424) (lf 7969786166841337839658) (lf 140753663541424) (lf 140753663541424)) (lf 105562444922924)) (node (node (lf 6375596055) (lf 1116992771199549494) (lf 6375596055) (lf 6375596055)) (node (lf 5839167571) (lf 1130500274902138922) (lf 5839167571) (lf 5839167571)) (lf 3383707) (lf 9329000538)) (node (node (lf 12819226795) (lf 15435874362) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930391) (lf 81368424022024) (lf 136904298930391) (lf 136904298930391)) (lf 3309887) (lf 954873077803057176))) (node (node (node (lf 614411) (lf 1008892085552283676) (lf 614411) (lf 614411)) (node (lf 11732417495893667069982) (lf 9150593984532266614870) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16712081639) (lf 81369229721620) (lf 16712081639) (lf 16712081639)) (lf 3391869)) (node (node (lf 10537312403) (lf 12214255660) (lf 10537312403) (lf 10537312403)) (node (lf 113813212455107) (lf 1130485979774369812) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147495) (lf 104465953325118) (lf 8121147495) (lf 8121147495)) (lf 1008906381149601846)) (node (node (lf 56627600613411) (lf 8855392018564662329398) (lf 56627600613411) (lf 56627600613411)) (node (lf 990910679573217428) (lf 138000521101360) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260687) (lf 1106026)) (node (node (lf 132504104607919) (lf 117660629778496) (lf 132504104607919) (lf 132504104607919)) (node (lf 104576584825608357357961290) (lf 792726996127137800) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408201) (lf 1008923970718318616))) (node (node (node (lf 253963) (lf 963870381587218472) (lf 253963) (lf 253963)) (node (lf 17248559295) (lf 126458870415456) (lf 17248559295) (lf 17248559295)) (node (lf 7584194667) (lf 972878684648833046) (lf 7584194667) (lf 7584194667)) (lf 116557561364504)) (node (node (lf 48929945346069) (lf 954873077803057196) (lf 48929945346069) (lf 48929945346069)) (node (lf 13758972044) (lf 101165137043478) (lf 13758972044) (lf 13758972044)) (node (lf 1693419988264583256) (lf 1071978769453793374) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 900825487919087680)) (node (node (lf 58827831877675) (lf 136351656640566) (lf 58827831877675) (lf 58827831877675)) (node (lf 135804250415255) (lf 1130514569895690302) (lf 135804250415255) (lf 135804250415255)) (lf 3162395) (lf 7113867288)) (node (node (lf 1499191) (lf 9150539933640156676168) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 4698177544) (lf 15101304989) (lf 15101304989)) (lf 3539285) (lf 85764860084252)))) (node (node (node (node (lf 1597587) (lf 10469343260) (lf 1597587) (lf 1597587)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315920) (lf 7453151215494289850380) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457383)) (node (node (lf 5435957261) (lf 13422362664) (lf 5435957261) (lf 5435957261)) (node (lf 98531217785703672605851654) (lf 137998775795720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080995317645164718) (lf 855785095410728998) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 10470121500)) (node (node (lf 10537361557) (lf 123152416636972) (lf 10537361557) (lf 10537361557)) (node (lf 62127843418185) (lf 1130534358689366042) (lf 62127843418185) (lf 62127843418185)) (lf 1157561459784024256) (lf 116557561413716)) (node (node (lf 7449485359) (lf 117653784674362) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332377) (lf 138004682096720) (lf 53332287332377) (lf 53332287332377)) (lf 3178801) (lf 12214255640))) (node (node (node (lf 22541666164741) (lf 105563585773596) (lf 22541666164741) (lf 22541666164741)) (node (lf 4362575931) (lf 1008922871877861460) (lf 4362575931) (lf 4362575931)) (node (lf 65428391780391) (lf 6493929535256949604372) (lf 65428391780391) (lf 65428391780391)) (lf 3473779)) (node (node (lf 12013723795) (lf 15033172008) (lf 12013723795) (lf 12013723795)) (node (lf 12101460469257547055112) (lf 666609718919331852) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1007699) (lf 1071957877793341482) (lf 1007699) (lf 1007699)) (lf 131950455947308)) (node (node (lf 15101075613) (lf 8855301946572114755638) (lf 15101075613) (lf 15101075613)) (node (lf 14295916739) (lf 138000118366250) (lf 14295916739) (lf 14295916739)) (lf 3260681) (lf 1106010)) (node (node (lf 16040583343) (lf 16643981370) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026697) (lf 101165136265224) (lf 136903762026697) (lf 136903762026697)) (lf 3440961) (lf 1080973869248479256))) (node (node (node (lf 1663115) (lf 10469851164) (lf 1663115) (lf 1663115)) (node (lf 12886466742) (lf 9150666042126304673878) (lf 12886466742) (lf 12886466742)) (node (lf 1974473) (lf 6272586621870053474326) (lf 1974473) (lf 1974473)) (lf 3506557)) (node (node (lf 1237015) (lf 7114014764) (lf 1237015) (lf 1237015)) (node (lf 112163810721930) (lf 1130500273425743892) (lf 112163810721930) (lf 112163810721930)) (node (lf 7986798647) (lf 111063023042628) (lf 7986798647) (lf 7986798647)) (lf 1080963975187660854)) (node (node (lf 88859811084653856798556166) (lf 8855401025763917086774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1761367) (lf 1130534360165761072) (lf 1761367) (lf 1761367)) (lf 3195157) (lf 16644137080)) (node (node (lf 131953275027600) (lf 126456722931776) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510321755) (lf 96761721257992) (lf 6510321755) (lf 6510321755)) (lf 3342667) (lf 14362001432))) (node (node (node (lf 647199) (lf 12214255656) (lf 647199) (lf 647199)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 7584194605) (lf 82468741349398) (lf 7584194605) (lf 7584194605)) (lf 126452897726488)) (node (node (lf 10330573011789929414664) (lf 954875276826345516) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1695823) (lf 1130514567211335702) (lf 1695823) (lf 1695823)) (node (lf 1153058410315055288) (lf 118753162035268) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 963880280480464968)) (node (node (lf 90068884532267570048622602) (lf 1080969471201902650) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1108004270019068054) (lf 1130534361105285182) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293467) (lf 105557411594264)) (node (node (lf 65425170161703) (lf 9150548940839411433544) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826911) (lf 5369282568) (lf 1826911) (lf 1826911)) (lf 3391835) (lf 900805692213231644))))))
set_option maxRecDepth 524288 in
private def p25061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6fc0cd80350296073c17f84a1093a10d42518d391b8101de497817d00ee01d43b78d3d1ae61ddc04680951b2e3684552816d0a45365e2368d9702da21ca6cbca9f156604bc1708aa1003e356a0bec1c102f914ae0a581cf1b2e231a0bec04f0ede1ddc1398089028605f4183830f171905f6139825f03ee1ddc0db8095011a00d40cf817d05c2369400f8d5b1b4e020c2aa852b0b0e37640b68aa5156237de0a5844102c5376601a8d6f02c2110459f417d84e6097c0fb8777036e00d40cf817d15662d04050816d00aa020c2d0cdb11add149e320858682fb045c139825f03ee1ddc0db80951ae6067c02b817d1b2236946ec816d153e2a840598035010637646f6855302da0d7c2938aa1082a15e4691810c82fb015c08b8035033e379404185530aaa149c29585950ad2161c0be8af31592168408f8df482fb015c01a819f029635bc236816d02fa063454d4df595e62b745528df381ea039a6f2c0a1013a2a6a6eccda7006a020c2aa852b0b0e35bc5798ac90b422d0229ec6410a79011e01a816d008d013e6b985a3009e37643b7850d15e237940978b070eee016c6ad8d91012a06dc00f8ac3096e2cbc59082e1031a129c596846d1259013e02780551a762c826f2c5a315e237943b78def033e1ddc139809504be07dc6f68deb165537c62368b2c9bdf0c1c5974ded8066020c6d980ea9bcb02b40598de49bd70d7c1b48415166537a605280829bcf198c2d64de59ab62c1a2d0c0571b422c2c04185530aaa149c29585790ad2043407583d306be10545a245239a7a356c05b8add1afe045c01a819f04e6364412f8ac503ee00a403285450a8e148c29385850b4205840e88485125d011e01280469bc7132c2618777043609926f0cb2d08822e2a6efc6530a8d35ae6b581d09bbb07dc6b74ddb960e110458a4dd9814a2cba68bc4c10a16345c31d4dd78ca616526d8cdb10b0d37565968ab31b82028469c4dd38aa219442a24dd186160c3c5c54dab8baa14be041852f0ab514b62c2858b0a4614b429c85d31b55373e2958a698aaa020a4dacda5033e369c5858b3f16862a9418784a714d226d40848dcd810615442aa85230a5614e42e78dab9b56012a6e5c083053e15546e4c6410b9d371e2c586090ba5371602a819f1b8a0c1c2538a8114d226d40bb81d10b3e148c2a88585010637040848b069b8b2cbc5c68dc1061e162c29685d3053e0a8c142835f172a0c4c20a4dc39ae62dba6e0c14b02bd36fe1428369054936ee1878b528b4734f46cd85a3167136de2b480e6959302b40598d5b1615168e6db876f0b46366c6dd8ac89b7b011c00180e683a7074c0414dbb831a36e628684b716d6129c4984db7969a366e0dd803b1b35168e0dd803b1b36168a6d1cda3010536d632085689b6715a46d8c6410aa9368e2ab8d3301cd168e0538da283a715640e9852d0b4536be6d68b1d026e2bba6d6c12f02662c0a6d5c007053d36a62368afe9b4f014c02a8b0a9b4b02940508ab49b47132c6cf81f49b432c2c0978af29b3f0164093806c8acb19442b24d699ad214e26cec36901d5366e10581649b3318b42be4d9782ee22326cac2710416097a0e7c19b006a020c0e7855504ce14ac12f858703ee05726b1cd630b09364e09780e69b2304846bf4d8f8ca216126c6c6530af1362e32885ca9b130c0c01b8133010615442aa85230a56179c2e7832b08020a726c3c5791b0b194c2a94d838362360613a82608edf1dbc5b84d7f80b604426b2c4cb098600e401d821b1ac935f605a80ec8b1315ac31685889af7039c02385651ac7194429c476f8ede1dde6b8822104c11dbe6b8820b166a08345828d631a7a2d1c0d88b5f03e62bb455d80f502da1dbc0bb87769af3194c2af4d639af22dc41108d6304c935e61308d6390e606ec0d88b351ac62d7a698c05f1a6135de296858a8c4719643114d758b16020c29685589ae708346b8c27304bd35b602d8d6c80f701f403d8d6f829605726b6c0bd0229073e0e78d6b8106167c6b4c6510aa1359e1868b929acb02441324d6382da2aea6b0c08904c9357e01d81bb02c918de01d81bb02cd14c629886369abb143c26483549ab7016c08a4d59837e09822d5c3f906a914d629a85aa8a670ecc27f44f7869617d427b85330c99355e1f5841c9aab135c279411d820e04726a3cd470b590db626e829906d9354e0f481f49aa3139c11184fe8b77139c28b822509fd14de29b85ba9a9f0cf41fd80db06ad353613582030b76352e33185a68b07160c2f8c6490be115ce29985729a9301141cb8bc68bfb198c2fe4d478cc6190a2fcc6630bf135160ec81d7012d0dbe270839301ca0dba0c1c1b50305350e279841b1a83191c324860e9a7f134c1c48337069134f602e8d3b836e060a69cc1d11a6f1614328859e9a6b022c0a24d338c5a15aa698c31305c134be18b80969a5b0c041974d2b816a0372694c3f505f9349e055827903c134962e583818ca2179a1bec381098a0df2691cab307a62ae2690c343068a008268fc4db075613da68ec4c91a370ff42894d1987ae142c2fe8d178cc619520c9c1930b3b142c2ce86390cb934561fa85129a2714141f182c907b5344626884db09ed343e123824911e1207641e82451039343619f8d0b8682008211cc50703ce093411f82389a130f7c282840106760f5a279c4d109e5) (q (ReplayFast.packedGroup 6 0x11b44dd4e4b8492345a724c1a3046a0044009810f059a06026e6c0311b99391e1b48dec9b6f19046db4e458392072c44c4e439ba22e4c1848b989c8315440414e3f96f6067459d4e3d9b4e2c2c0a58d749c770ac41984e399c7206a40d58b269c732cd40d38b7e9c1f06245a34dfb9c4e2d0a598c441166137e62208b2e9b7b07fc0fc8d169aeb35d40af416182c234dc0ea4db181b60d6a31ec6590c7a13026c2c965049a26b26bdc35f082e103a6b9c24d0f55359e7138b4696f7068c0cc8b4e96c706ac5a34b5986d22692598c2ad053d2be621a816684af095c251826703c115b622684a08a8300c42a086090b16057400780051af5150601885410ada36f2188c3111acd2b866d88160906306c4132457b816604bc02a823503fa042c70f8db50af5037e021803f166205b406f8b4d1c4e2ce40d0814b0062132c2618d8316c2085c4188af901ea2b846fd813500aa02cc5b18b6b16ce0a041818ad9802a020c6c285249063132c01c80ed0b6702d40fa45998c1216622cbc4b10931037e598816d01be065c0d381a10afa389c2c0cd83167515f659b833380ba062206fcb3109e2037a165c597163d037e0b6803f0086011401884cb09860b2c6c18279015608a410f80df1ada050c0a4857d0b02105c28781f3025a2b6402c8e0d00a604c403881e303660b8c2518aed15d20c1c29783328b03105c08b81f700860114018850f019204b470780591c1a014c09880b100e2078c0d681b305c6128c2c08b43046a042c2bc86530b6609622c0c13100a60ccc2f685b90ab61604041810b060e165e11a8b468afb105c05582791b0600c42878e0300a607cc571812d01f601647068b7b00e2078c0d9842705c6128c5bf8b7916fa0c4419981330a5d0b2e1658b4f1ae62bd40f980f515bd0b2e018824b03e62b7c07d80f516b22bd46b68b0d02620b2c294c05d030d0b2e6b68b0d15be143c59b8e2b02960b2c563812d02322d4417e8b5705d620c2165cadf1ada2c34058805300b2029c6fc810b0af615e42be86410ca618b429485530b2e0054041818104fe0bfc16582e116a937e601c8117019a050c0a2822101e60ed46fc89848b9319042e44e378b72175271ac4b103c138ce02c818496632cc40f98b249c5b06cc6e9c4b109392cc65928adb01ea2bc46b68b070a1e2cc4561812d02322ca417e8b2f05d6212a6c3cdd301052cc656d80f515e235b45838d73164e04c402980fb166238b40218045006238cc5918d73164e06746c34e318aa6020a6c3c0a700b235b45838d73164e04c4029803900da01c408b82e31c62052411080f306ea061c5958b3316420c3411a80831b0e042a718c417084e2cbc5998305010638c41954e33814e09e40a48417084e38345978b3303c6065c18284a301060cc4718c3810aa138be2af80d09c5b02c40578b071ada2bc2715cb37046a2d3a714c05d0305389e02e8e189c4700c404d8e229c4b03d45704e2380ca0124710c53d0a91387e05980e69c3b08d40bd43d987be0cec20083d89c3700ec7054dfd83620982323c05502f516fe12281c704dd04466fe805b118e081428784cb099226ec088811f03ea25f411189e10fde2a2411f84d1125e071c13785bf0c92191c1ad8a49074a13e270cc1ad031116be32c85ae9c2f088410c454d8b3218242a64e0d8152076a6fecdfd1c1a2b6270acd83161937f65878aa11bfa08144638e0f0fdd384e70385be9c1f00c4064850f01ea011402180fb15de2c6c106820f16222c1c0d3816d161a02ac0a48143084e04b458e8b1900b204e418281e303b601c425181ad05c60cb46d3852f8a5e17b26fec0c9040a25f6265822103e916b627a85a78a16191432c86568b2318e42c8420592e2383c6fe87570b5a25f41028ad91ada364456b8ac103fa2b8456d827902ca06d456f85a715b908166fe87570b5a25f446382051ada36443f78e1304f22aac07a8e009c27384c54f8af502da01145788a0f08aa05a2709c0f503fa2a6c5538aa302ca06d455285a7831a24ba102ce0f0a1e13241028a4906ae385470942059bfa26ec2d6897d161e1fbc13c8b0d151a079c46380cd10be089c09f8a8914f6136c68f86431542198c0b680f50b4e081270ac7ef118e0ec450780451541384e3f7875701e629740728aee9c230ac46b4c0831ad20122707cd391c1b07cc5874df98a1e13246fc44f789a20ce41d283e109ed382e0d781649c1309c412f4da189963682027c04f164517fe32c85fe9bfb382c4f087591bfa1fbc70682731c0638245714e0d9c1a09cc5884e0d816e047c0894dfd899637f2705c26704be380c588805b022a02dc57187ef1c1303d45564e078c92191a702c5590105380e5888d6d15f5380657c8dff9ada2c3a2f7c6590bdd37f60fa8dfb9a722c3a2d6c2670b5a26ea4dcc4a7137137e61d7835692fb16b44be4dd984e22c3a2d6c971049a278229bc2690a6e16b26dcc05b030d049602d8023004a2b2c57180b7024a044a6d2c0a71b3d157e2af86530a75368669c81f49acb2c2c2368b1680ef35943b78077038236e26b2c0771aca21cc592816d1555348e6918aa09acb06fc03b8d651b3b11340b34ac98332066c590452380662d1459f8ac9026e367203bc1c100ee148c0274d97841a099269cc0b71ab501de03b8523837e1dda0e7c4990942128c17f81d282fb) (ReplayFast.packedGroup 6 0x383e249849108ee35aa57cc09b01462d0c7198ad09507005c21c805f15f206245414dbd804601a242ec48510b92a0e00b831100a604cc1258e390062020c2ac86090c5e155432085cf0986113c1e683d10a022cfc5488b2108822a0c4db8491046608b423b8b431ad700c41588ea105460a247314af980be383a54ccaf9173110e600b83d3079a0f44188813300a62e540518a9908722d046b58b77037606c45968b550a5705b42954d6b87a62e545cc850d046a35ac0d78dbc9ad70f4c5cc823515f3130c227843f9bc226da21cc31100a604cc5ca80a30062065c04185590c1218bc0468b99152e140428681b7030606b45bb8b2d096e2d54253816d091e26f42488d6b046608b421f843908f6345a54cc3d3172a028c00b8b99079a0f44188813300a600c454c83331682069404185530aaa155c32986410c5a16542c385b515f200ec73c8b771d4f360c2d14e79972a2e6428682350dea025c0558dbd896e2d545c3c4a713792be60d28b2d15f22ddc132826103ee11ba57ccb2d0296069454b813300a6140411a817b0302095412c847b048a11ac6de4a99802e0c62237c0311ade05b45b4827116a9005e57c801700be0c5416e82e117220b8c13f8b87004e0ab45ce80530062028c181818f032e06cc0de81bf16b62ccc5be816d02623a220c7c3030146127425084a3086a0cb46928ea0802f2be45cb83cf07aa2a6400b8053006214045ce80a3060239e404a8197036606f40df81b916b62ccc5be8b4502da052c0988d75010610d42a98555092e194c32084a30b2a161c6b581811ade063c0c5846f1b7939e657c8b9d014600c473c849d09460ccc5a28ea700fa04c46d68b7d04ca09846c181f70426099c5ad8b331a6f05b40ea8d371add3a9e250843515f22e5c7598b7d1d4e2e4474ec30100620a1474e4eb3894210d418080a300a600c40d180830aa6155432986410af216542e78e4917223a860188e9d85620a7a73ccaf9172e2e740478b911d3a2df40c48b451cf23a846d64eb19ade16142968e538ca210d42cf8e53093139e613082b115f22e5c14283010146014c0188ea7053e10d424c84a31cf206645ad8ead84e22dba73cc3010106154432885e71cf13a9e5cb83010146014c01885cf0c82155404181991b062d6a74ecaf917220ac4142808f0602028c0298031026206245a281a3010615442aa86510c82179c2e7829f086a12642518e79865a0b945c34b2980620c346e78b2896a3028404d8ac6965300c42e78587053e0ab45948b51029605b40af4af995f206fc0cb8095011a0f4c73c8b7516ee2de4745c2dd05c20b8c13f8e929cf32be40de81b3032e025404683cd07a20f4c099801700a600c473c8e8b05ba0b84171827f1d3a10d424b84a31d4a2cbc5ab8b8d170605b4050830d004e0ab4744ce8901053a9609980530062028c1828e9301062e042a882b70ca23a8e2f3832c9d3b04cc0298e9d165e2d5c5c68b8302da02841868e9f855a373274ec13300a600c405183051d262cac5a98e9982963a560b68d749d1700c42808a97172a2d5459680a3060a052c0b680831aea15442a98555086a19443298641092e167c2ca8587094607440c0815d08f6062c2178dbc9cf32be40dc80911d152be657c8e949cbf0ab45c14af9802e2be41e9831517163a6472f4af99d463a7c0d18e9d07a604cc00b8053006239e45ca80b301460c1404185510aa6155432886530c82179c2bc85950b9e042c7588b95060a023c049808b17160ac457c8ea702f53a7e1e98e9f1d4a017c18a801b05c13a7601c80170a1e3a940d18e9d07a604cc0298031172a028c18280830aa2155432886410bce173c7568eb1893a1284251843517163abe18280a300620ac4198840105453ab602983d3172a028c0998031060a020c2aa86410b9e154c32985950af200e4047808b17160ac457c817b1d4e042c05680111d570a74754c35f01dd2be6018801302960a7c57c8b2c9d4f045c036850f05f22b3c03189969d4b3a34745ce8b167d3a7e1998b40802f005c75281bf1d3e2df2752ce9f16fa1ddc5b74e53894607526c4c01b012d005e00b80531ca6017c18a82dd05c20b8c13f8ea5032e06fc5bc8d8916e93a967298ea3862a3a5624e84510941394e00b83d316ee06fc3bb8b68802f0f4c11a8e95002e006c04880930312394a750cd9716dd3a7e11a8e8d16893a7602f831505ba025c05382fc9d332ddc0df8e989d37029c04b4e999b2e2da274ac2351d2a3a5e7468b3e9d2b08d47454e9183722d0a745c3d30a1e3a3c02f831505ba0b84171827f05fa3a447498e8b16853a4e0298d8981460ac46c44e91832e067404b818901522cda747cb411d1b0174745c1b903113a262aa853d00953a1e7148b429d0b2e841b48b049ce7132426183831ce53a0e1838b8c9d03365459c4e7f846a26b273ec55b010539ee11a8e4c9cf32c0c1e98afe9cef0c045cf4e7596c62cec0d28b7e9ce72bcc5a28e7186d22952737c9ad046a2bcc5a28369081539b60fb82589cd70b8c16e4e69856203d40244e6785c60caa732c0f501d1398e1b38d169cc310d40b581db03ee099c1294e5f89920ffc2618383135a26941e98e5d86d22bfa72dc1111aca2c7a72cc46d05a92d8e0d18b629caf07dc0b24e55861e0c0c5cf4e5385c22d02728cd9516dd393e29e85ea9c9b))) (q (ReplayFast.packedGroup 6 0x370c707c2b1173d370e02e8031053a0d7c20a8095030910e618b84390adb06f42b6443984b22b4c6e184389b9b07f42a04dc395f22e2c5bfc30117192be6184830317292b4e0ce81a7164510e609880530062020c2aa86410b9e3a5c18b841506be00c47478285054a0a7421a82b11d22128212cc3171c590956059818783fa37b200bc017030e09545c88ad315f209645be84391b8636b221ccba116fe069418780530062052c21c84411c1e35d212ccaf900a604c411a825895f3028c5ce4259974209645ad8b9d0ddb143425384b71379096612c8ba117220c3c0d280310106155432085cf0b0e1bb401d85570c5a16d40d78b9d15f23a8421a8e6d02d52be60d7805f04fe0b8404582328ddb2e840d28b91061e00c42618b33089e052c22081630dda0a8c0fb81fd06be03cc5814ad3802e061c5d0825517220c3c02f8053168a060c59981a908822be469e8b7d02622b4a57cc187168a028457c81ad16b52b4e02f8183166609645c88ad31b9a383e0b68b5a84b309645c84ad380be386212cc2b11739095600b818717422e5c12a80a101362d6c5698d8316fa124c12c4d6b888226ca249c1ad1c65095600b818717422e5c12a8b7d1a7a2d14236849316ff2ccc72885a28927061c21c8b5b02da231a21cc1b11d5a098212ac017030e2e8412a8e2904b339ec5a24255802e061c5d0830b00a604c401881ab0106154c3298595166614a45a2846d046a052c0c04187802e10e40c3849304aa09640518ea716f109660c380170872124c12a8a91034a0c4409980530062020c2a885550ab2194432086090bce173c31782590b462d3c5ba8b790f57129c1e8848e84b3005c18880530266061c21c849304aa2a440d280310106155432085cf0aa219442f38259166226ec5bf83d180be00c415883cd090a1eaa1e6c2b100be00c473c425980a604cc0d283cd07a208dc117825916632de454acd9516d509665bf80310106154432885e70aaa19042e7805f0562096421e8437094a1eae198832d08020b8c14e827f05bd129626185010a1a12142528a0f1a2e13442698a95151229246ca83bf09fd096601880830aaa19042e785590c1218bc2808e0f1b062a5212ac13300a608d412a888d00861eaa12ac1a3062200c404185510aaa155c32886410c5a179c2e785b504b235ac12a8e9f0a1a12dc5988b569d3f26ec02f83110062143425b89bd090a129c5a982b11cf33a84151827f0802399e73382de9ad70c440d180310106155c31685b50a1a2d7c25b8255166326f40e6888c84b30c4401880830aae18b42da8259165307dc70d4a838062020c2aa86410b9e154432885e700be3a84757827f09460b8404581e08927061c21c801709262a0c59480a101462de40d88b569653005c21c818709262a0c548805f012a0b8413f8197062204cc02980310106155432085cf166206c47598b2908823ae2598c017152200c45ba8b2716622dca541c05f012a0b8413f82dd05c6065c261844f062204cc0298031046a2a0c04180a3171a2e7c5c3cdf9136d2a0e0cb84c3089e04cc2ab862d0b6a2a0c12c89b713761214752888d02b62cba541c5570c5a16d4261844f170e2cd2249ca8309262a4e05080a316f2360c5ab4493830e005c5418a91034a130c22783110266014c01880830aaa19042c38e9f1d6639e4188805302662a440d2803101061564304862f0aaa19042c385cf0aa219442f383cd07a2140475d84411b823abc4db849302da11dc11b822f152635aa75dcb271d73013c5924eb396ea2cac2958b529d3f005c18880530266061c5418a91034a00c404185550c82161c261844f1d663a7c4db8b7f1d6f11046c18b269d3f014c09981a50062020c1e683d1046e08bc74f8dce9d6b2dd4130827116cd3ace73c8b8c9d3f3a7c5bf4dcf964e373c1304e9f8ab2182431785550c82161c2e781a5006214040a584411c1e058c54a8e9383ee099273cc1a500622cbc5bc814b088209940fb816296ff360c5ba4a83802e130c21c844f030e04cc0298235034639e44db8a8301462dfa541c9bb0986113c4db8485137a143425b83110062020c2a885570ca218b42f385b504b2095413386f300be143c54182dd012e3a2e05482fc9507130c22789b70622022c54184411d162cba541ca8316553a2e4dd848505620cc420b81489cf339e40518b9e9cf32cd40d184c3089e0c4401880830aae18b42da8b869b1336241704b87936e0964541c15b1119061e00b8187150638a47538b3a9507005c0c38a91062204cc0298a83170e065c0db81ad16ea2c9c5a78441014205b474f8b72970f2a0c5c384389b9f09c45924b8780be06225bfcb2f08822e32548c76f16fd2a0e0c38017062204cc0298031168e2c8459d81a915222be46e78a829523005c5a38b2103522cfc21c805f012a0b7417082e304fe2a42541c56904ca07dc2918af31b2e2ce20c3c43900be061c21c805f15060254170827f05ba0b8c0cb8b3f15233a4c5a14a838872005c57c8a831c522cfc7148b6300be0f341e88b43045a022c745422d9c522d0c158831100a604cc0188b630106155c31685b5168e14341168233096e2e1c59b42339c522d8c12a82671326078422c8e62845b38a45a1831100a604cc0188b6301061564304862f0aaa19042e78b4715221404119822d1c1e10d4731c03b02cd) (q (ReplayFast.packedGroup 6 0x65c0d48dce879f054400b850d062e2a441e78b75171a10f45a984b70b46129c595816d119510f604a81511d6a0f3e0a88017062e2a4426183cf16f210f45ab85a3165e113c220843f82da230a21ec09502a20f3c5bc826104e22daa1e7c151002e0c5c54883130a1a10fc1e784b7087a168c5bb8b4f08da129c543443d802e0c5c28683cf096e0544548843f034a0ac418982ff00a6041401884c3089e10dc2368153010604244dd443780622d545968de102da37120a9c5550c82173c2a886510bce0ac401882851d3a0a74220835f1646103c2538152879f054400b831313660f3c5bb8d9516d10f3e1e78151002e0c5c5488e4d087d0f3e00b831302a20f3c1eacd8316ed0f3e17f805302a2005c18b8a91087e069401881090106155432085cf0aa219442f3822f046e26cc15883d5079e0a1474e829d086e10f41af840f082e129419849b382a2005c21f8313012a2e6c4d98b7704c209c45b449b3802e0c5c261844f02a22a4404a846d136611046e74b9b82a2005c18b8a91087e069418982ff012a014c01881090106155432085cf0b0e373c0a584411d3a058c7498b76887f005c18b8151087e2e6c71485a316752e6e00b83170a1a10fc25b82b102a22a4404a808f020a130c22781850b0126d64db84410dda2c8a4c6c19f03522c8a2c0c031166e2c840b68441136910fe0a8843f1c523a0459d443f82a2005c18b8a910626130c227898d087e34645cd84930b013466287806105ce0be44cb498d82a2005c17f809500a6041c4c681831736124c59d826104e22ce25cdce271589263600b83131c4e2d020c1c023050a0b9c03385490a8e190432985cf0bd235ea0a8c15101462e3400b81510136028c568805901422d5c12c82350132130c0c1841116fe38b45cf844f165e109c2208b83058a26325bfc03b035e025a0c1c0170626060a12ccad109262d0a0c1c1510146026c05080171ba22e545ab8ad1092639ec5a14151802e0544189825903062dfc5c68b85860e15b45c94b7f80be005c18982e1170209fc16e82e3165638cc7168b53171a05b40138031056e012c29d86530b8e0a5a0c1c259002e05441898183061e0c0c5cf856d00be0c4c170827f003e006c7168b7e97070acc1568b8496ff068c0298031165e2d5c5c1814b02da009c156804b0a7219442908585002a35bc05981f701da2c0212cc01702a20c4c2088417082a0d7c02f82e104fe0b741718183034604c40298031010615442aa86510c82179c2e7825917022e3457cc2b706552a5e02f82e100360b740d78097015234a212cc0311af6397c14e415182a22be45c5815115f22dfa0a8c18302a2096473d8b8a84b3054400b817f172615b45c5801702fe104420b81830346014c09880310106154c32985950aa219442f382351656052c0c082c91726096454b8497094634b45c64a97806210d46ba816d16a509660d9825884ab04c4029825484b305fc6e98b9282ff0c5c5c941518306068c02981310062020c2aa86410b9e154c3298235002e0ffc28082591cf62a5c0a8841506be2a640bf829c95330ac45ca417f8b2a15e4029801100260a1c085818102f60f9412484671a3105460c181a304b239ec0a88483046a2e540bf86ed16a905fe158808b012a00ec02981310062020c2ab862d0b6a155432085cf0aa6194c2bc85510ca2179c0bf8a8f9cc23a820bfc08b012a014c008810b022e077c2518d3502a7105c198415184b2120c0c181a300a604c401880830aa6194c2ee85950af208d454c84830986113c11a81a30262014c28083d5079e392423682d1030226cc0bf8481001e052c0a98151087a042c5478e4a84b3005c12c8b9b1732383e18b856c9737060c0d18053026200c404185550c82173c2a986530b2a15e400b8e491ca202540de841506be383c14e425984b2060c11a8b9b165a2d540b6888c9737060c0d18053026200c404185550c82173c2a986530b2a15e42a886510bce08d400b8e491caa374420a841106be0a741598427173509660c181a300a604c401880830aa219442f3801704b206bc7288b99062e127420884a3172a105c71d4e518306068c02981310062020c2aa86410b9e154c32985950af2154432885e7046a005c7248e51056235ec14e82e305920b9c1af86ef082a022c18b807115a9096600b8e6d04b22e62736c1830346014c09880310106155432085cf0aa6194c2ca85790aa219442f38235002e392472a8e5103662e7a72ac031056235ec14e82c906be060420a814b062e2cd2728c0311ba210541af82a5086a12845cf4dd1862e2e7a6bdc03105620a746bd832a8307005c0c18dd11c323a3472a8e339d062e4a70ccb3f06062d0a6e8c5290626104420b805f05c209fc16e82e3167e2cf471982ad0b9619442f3832b1685060e0c18dd1030606ac098801700a600c404185510aaa155c32886410c5a179c2e785b51c3238a45a08b3f04af38a401882851c66095c5a18b37094e0ac41988d7b053938ce018841506be0a741588b4284af06bc1428e29007606ac018808b16860ac474e829d086a0d7c207841702d60cc40fb82569c33060c29484389b8702ac04b44398356014c09880310106155432085cf16822c8459f84411d3a2d0a0c1c01708722e6473b8b4700ba060c1258e390262014c01880830aaa19042e78b93050a) (ReplayFast.packedGroup 6 0x125473a801700a600c4041822d0aa6194c2ee825716fa2a441898b77050a2b0a12bc2d31c52125473a80530062020c2ab862d0b6a155432085cf0aa6194c2bc822d011606bc01d801704ae08d40878011151d095e7148b450626155c31685b50aaa19042e785510ca2179c7148d6704ae2d02116c49505a6005c1168b3915c32b845b04b3987fe130c26483831ce22bea116c0530062020c04580171cfe155c316860705a606bc00b840b08120d9420c822c95c300ec1078e0a959b39fc59f49b5826204cc5be4495892a0b4c7148b3916c226ce00b8e7e892b022c16981af007609e40f0849502cd05462aa86410b9e154c32985791d3a3a840a88b7685a7360c16945a595c2020a1e7c1a11add0b4e16983cf16f1124e1f88d16879f0b4c00b89ad046a37ea169c49305a62c9c1e78017136638b45488b75098616924d9c01700a60c5c1898b7515222ddc22082851d3a2b0c2e689a78ca61772169c2d309270bfc18183071c5a2e4a169c3cf05a638b471c84928ddb01740d68096892710541af8e2d00a604c401880830aaa19042e784390aa6194c2ee85950af2154432885e70822105c5958b9304aa2bf41ba8b8f05760cac17184931716156e02f82dc8927005c02986ed05ce39645668493167d10e601882b10ab50b4e09883cf002e014c0188317062638e404185510aa6155432886530c82179c2ee85cf05a62cac5968b35050a26cc6bd42d380a604c401880830aa6194c2ee8313012a023c00b8439056205fc5c589b505a611b4549443980a604c401880830aa6194c2ee85950af2130c18b844f0626024c00b8439171626d437682ce8873014c09880310106155432085cf0aa6194c2bc8017087208d408789a7015a00440598441053a3aa458244399ace389c21c4b87860a2e425c0c031010615443288539009600146ba45d5815605121e7c3cf0baa2dd2561ce59059e2cec1738493159517561e78017135a08d42ea4a93830a2cfa4dac2e517011bb609880531c9217567138b3e879f005c26183cf1c5a113c2ea8b270b2e2a422eac3cf1c5a38e41588303002e014c0188131010615542ab86410c5a173c303855b06be02ac2ea805f05c2006c00f8097035a03bc73745d58aaa19042e785530ca61774261844f0606005c02985d51d421bb46f08441059e26ce72c82e71642124c56146ed8606005c261844f0baa154c32985dd00a62e6416782e51711175614d8a6a8ab70a74151827f050a2da46f08b98879f005c26183cf16fa2c9c099855b152216962278597888229aa2adc0950606005c0298031062a2ddc142855b02c23a722adc5cd0b9e194c32085dd0aaa0b3c04182e703422b2c2498b3a879f0ac41818053006204c41e78e390632020c2a886510bce165c1af85a50126023c077855b003e105c73345a580a604c401880830aae18b43038095011e005c0c48e6e8b2f155432085cf0aa6194c2bc85510ca2179c098808b011e0ac4181801700a600c414e827f00220b7c08682e3022e0cac252c41702890f3e0988095011e0c0c0298031079e12922adc08b0126132c26180f3029209e410b44a58106068c0d383d5830a2c821e7c315012a0c0c2a985550ca619042bc85cf02a23a840b0c4350b2d0546098801700a60044142810f046a3a3a00bc1511526058400b8b8c82c30f3c0b0856d094a168c1ea44a59b060f520b0c01702a2058454883d51b06143425b8b2b16a605b425388ca87ab005c0a88b7485b3020c6d980e882c3005c1e78e2d02c22d4c150c19b165505860a883cf1c5a005c5ba8153806206fc1308265093a128413381f7094610d45a98b2b02da058200bc3cf02a20f540a980170ada168c5bc401782a60f541e78151002e014c01882a115220c3c252898d0b9e19042aa80830212130c2278b868543054c72f83cf07aa054c00b841506be054416c85d50062127425084a3086a2de45978b570ab609840b682a104ce16922eacb2f03362d5a2d2c5d503aa16e42d2455b84fe0a145b48b9485b306fc5bc415387aa005c1e78411082e10541af815100a600c418182b102a638a416c8a910b462cec5a781a5094e0cc42f685b90ab6020c08486ec85b306f44d9415385620c0c1ea8017079e104420b841506be0544029803116622a444c689b50212020c0a982d8936b130c22789b496630ac418180311366065c0df81b916762c9c5a7814b02da10f414e827f050a2da45bb443d8b96174c32886090bce162c198815f094610d424b43d582a210f41ea8b3096d7084c13243d5887a005c1e78411152e05441ea815100620f3c00b841506be104420b843d035e0ac44d98a910606014c142829d0b96173c32886410bce155419582e705922dac04181090dde2e6e0558b7e96d738a40d28ac50eb202a45bf49b38606127425084a3086a26ca21ec151087a360c5bc44a5861e10541af8031094a09fc1428b691bc22a641514b6980be0b82252c30f082a0d7c0188df9054910f60a883cf1c5a2a4475b8031079e005c20a835f0822105c0a88e2d15220ac425282d9061e130c2278053087a26da4d9c2a31a4a0cc216cc30f0aa2155432886410bce173c195829d05460b8c13f82d91bc112961588151079e38b4548830f002e104420b841506be014c0188285053a172c2e786510c82179c2aa832b059226ec21ec1090106)))) (q (q (ReplayFast.packedGroup 6 0x7560c48b4082e7005c08882c902a1054e09a8139160635b458e415180ae0ac401880df010610d42a884990ca2128c75140df8062015c6d58e9c802f005c06f87e1008622e206fc017045a054416580df0ede168c0a981731bdd05f60188d3681bf08b406f8151059610dc17f807f002e014c5ab856d165e05b40be888502ee22da0c2cd8513b1054e6dd8b5e82a308b400b8153059606142d1815111710616165815301be06fc1328185033207540fb8053165e084c2b68b01171a2b0c059812f1c8d07560a9818503320b2c0df826503ee098413380df00a600c40b68d6f0b16161430486510ab2167c04181d50266128c561849c886f34f45a142cb81be2de44d9818485430d7c20a418581be3a1c0c242579be22cd20c2c0df165e054c00b817382da22e20a9c0df045a2d5a06fc22d01be0bfc0408303060e2e4c5c2815316a60c1c1818b93002e2cac5ba816d1d1a2a5470c415182da3ae206fc173045a14340a884b701be005c0bc8b9282e708b406f8b5282a3037c0a881bf04ca05cc1058b6682e708b45a981730542054a0b9c1bf04ca07dc0298031062e2cac5c8816d033604cc69e80830b422cfa0a8c0df16ea005c73f8e9701bf08b400b84c30a1a037c25b81510b461dbc22781790b2e2c8a0a8c22d0a1a037c25b801702e638a421b81510262148a0a8c0df02e638a473a8017045a143425b843702a20ac40298031010615442a986510ca6179c2ee818515222cec25384950e720cb47358b76830b037c0b98e291cea014c01880830aa6194c2ca85790aa2194429c8017045a143425b84370562095c11a846e82e708b428680df096e054400b8053006238e40b9808302622a440bc8b4e82e738e428684b7056215442aa86510c8214e42e7858708720d7c20a817302f23a1401c835f00622cd4742816d009600140ae81f701e505ce261844f1646165c5af40df82a20ac400b80df037e127425084591409037e11681510ada037c09889b5082a10441af84171661037e0a882b1045a014c018818516f6020c2a885530aaa194432986410a7215e42ca85cf0b0e05cc06f8235164e05b45c08d6f0096013421a81f7000e128414e809106be03940798afa81bf005c02980311312043c23780030096012423180df135505ce0298031045a2dec04185550c82173c2a986530af205cc00b8e2b0dd6043c056801101660a747548af4830b08b40c282cb15a6066c59342cb830a05441588e8d00a600c404185550c82161c2a986530af21544328859f0a72005c5908b3b02da2e0402584350006001424b810f02ba128c12681d4830b08b47468b3682a308b400b850d030a38a40a885a3096e10dc1658131136a2a4459d8313094e2ddc2368a6c8597005c11681851c5205442d1850d096e10dc73a82b100a600c404185510aa6194432985390af21654165846f046a148e0bc8a9088df005c0298031021e26a4001800f009607240bd44379c5626b2165c50d096e2cdc12bcb4702f3129c5394151830a025418b8151136a2dac6d64151862a0c5c0c28e29012a0ac411680170062130c264815104c2099413381f70416084c1c182cb04ae06641698a5102f2267a12bc2b1045a014c01880830aaa19042e7856904ae0b4c5b78ae11cb90b4e5ad836915e90b2e5a28b4115e60a1429183690ade38dc14e4151862a0254158822d00a600c40a88315030a38a4116801700a600c459d8b371682067414280830aa6194c2ee82cf05ca2cf20c2c2b1045a005c08284c30a1a061425b844f059604c40998a9114e6129c5918b5b0afa11041898a6708da10da165c22d030a11bc04a80530062020c16985550c82161c16582650ede07dc6fb8eb88597061416982b102e608b423780170b020b2c73f8b268597014c01880830aa6194c2bc85510ca214e400b810502da2e04025844100062a44165810e8b0339fc5a7446f9c7226343b742d3845a02540478105056206140c484c3089e143425b8581168d061604a82b1045a00c418b818500fa04cc4da8b3316b60984132816d04ce07dc1698eb116890b4e04a808f0311061618b8095045a014c01882d304ca07dc0c28b3316b605b40cd80830b422a5a0c2c22d030a05cc2378ac903422c8a237c185012a0b4c13281f704c2099c18a82b1045a014c01880830aaa19042e78587159a2b842378b2c95c3014c01880830aaa19042e785530ca6177400b82851d3a0b5421a81cf839e05dc4d64acd812a00c45aa8285053a2d341b48d9715e9061604a82d304c2099c04782b1045a014c0c24a97812a023c158826104ce06160c28a968afb02542be4a9780622cdc590819b02da020c5c08e530aa12a5611a888485a7025404782b1152a06241694a95862a0254158822d00a600c40a8cb7b010615440a88651086a179c24c84a3065a26cc5bb82e516e50b4e045822d00a600c459b8b3b164206740b680830aa2194429c804b004600945628d9f15b908b6169822d151e2e3454782ff06120c345ce8b95152e1042547c2ff06060c045c38411152e2e2a116c22d05a62a545474ac3862e2e72547c22d16f2005c73f822d1d0e0b4a116c22d05a606bc01d801701561d0404b422d9b0608b224ac2851cb1095e14e8011050a03ac57f422d845a2dd41698e29045a005c566422d85a608b4098812f15c22bea116c2d31c52) (q (ReplayFast.packedGroup 6 0x20a0c3c4c302c2113c71c8167002e044426584c91c86061c2058d6d0bba087c1c181ad02fe0154233846d1bc22e5c1198afe88cf016c08a80ad1ada005c0a98b051d0a2cd40fe8ded0873026c166418782c2390c00b81531c72059c08880310996130c051846700b635b408a85dd043e02b405b81ad02fe061c02a80830aaa19042e7856908720f341b48da888cf028c7218017163e2c1c58b844101bd0b2e00b8e5a82cf058400b816707a2054c1658e2916c62e340498e29081635b40478115015a0f4417f8e0b03ee08b45ce8b0116860da420cc0551bd9102e00b8b188597059c1e882cb17190f4604a808f002e04446e88313172a11b40c48b428597130c0b0844f02ce005c2648b9f16322cbc5ce84411ada2c041c1823386d2296a0bfc4c3089e0b2c119416785fe024c0478161002e00c4051816702fe054c1e88e2916c605cc6b68115015a02dc59f8afd15ca015407a80831c1615540fb8db687a3005c0b3817f02a6058471c83d082ff02540478017022205fc1898a93081311b45c543d181460bfc04a808f006205cc6b68115015a02dc0c48b3f16562bf4572805503fa03d46d1423185fe005c08880310456015404185550c8215a41e6846d165a2bfc1188ae6879b00c45828aed04622cd2115c2ff012a023c01881d516422bcc02b81fd010636cc6fa4173802e2c520b3c0950126023c0b08017022208ac6b68115016e06245b1806b02ce10d40b9831306ce0c6615880a305fe0254047803101be075457f8ae700aa009407a8d6882e7132c2618161045635b40358093011e045404a81671c1608640fb843503122d8c00f82b101460bfc00b803102a60c6416f82e302e639cc02a80830aa219442f3832d0946349a0b9c319002e054c04a808f045604540c48b63016e02b46b680a305fe00c40b98055010615442aa86510c82179c2e78569079a2c0c6f98aea82e70254047822b03122d8c05182ff002e054c2648d6d09860e0c18c8b4515e609e41b48733150501ae04a808f022a062405b80ad1ada005c08884cb0986087c035831302e60d9e09a8b0515fe095e2368af282e72d8c05182ff002e044401881730596015404185550c8215a412b803108822c14576823183fa37ca0b9c4c3089e028c17f80df165a08c457f406b9ada132c261821f089e0254047811503122d8c056801f1afe045c15880a305fe005c088803102a60c6416f82e3030e05cc73980550106154432885450bce0cb44d6817700d629ac24282cd9b222b520c3c4c3089e2e845998b03088208c20b9cb630562028c00b8111006205cc1658055010615442aa86510c82179c2e7832b07a21004582818716690b2e5a38441164105ce261844f16c6028c018823300aa05ca119cb2115e608c60fe896e84570ac405182ff0116025400b8111006214045468b1f03560b2c7148da71616359423584670626054c58e80830aa215542ab86510c8218b42f385cf0b6a181c1e882330812102c115823108320d9c1b28d168597005c58f81110986113c58384411c4e35941898a6b002e2c7c58384410986113c0d580a305fe00c40a98319163a1d440b9c0830aa2155432886410bce173c1e64161802e06cc116816116222de402d81150032370c00b8e031622016c08a80b715c603d4092803105fe0c5418b8b7716fa2dd4142857c82c306cc6e98173002e130c2648317059a058458c8ac31ada0b2c58042cd802e0c5c0a982ff0126023c11681b300622a4c58a8055034635b408a808315fa02b405b855515ca190407a856901ce0b340fe8b2a82c3005c18b831502e6130c2648161162e2e5c6b68aff05970e0c738416182c238a400b831702a60bfc049808f045a06cc01882cb1ada045405680b702ce10d474e80df0ba2068c3168b4515e62b742b5858186d23992165c1611c52005c18b815305fe08b40d98b0b034605460a882e51625058600b831702a60c5417f808f045a06cc0b08b2d03aa2c5c5cb81a700aa0b2a0b0c017062e054c17f808f036606240b081a3034e2c820b0c22d0366058406f4173845a06cc00b817316222de402d81150032370c00b8e031622016c08a80b715c603d4092811100620bfc18a831716ee2df42c08b748bbb016c08a80191b850966164871a82e708b40b98e2c845b005c04d80a315a2364458c4173802e0c5c0a9831505fe024c0478259034601540d98031010615543208569045a0b340b98b19158635b408a8b01015a02dc2d0c3691cca2ba2166c01700622c546b6811515fa02b405b8ae501ea039c0fb8e0a82e7005c0188173162e2e5c6b6811515fe02b405b83691cca2b9a116c25900aa068c00b831702a60bfc01880830aa6194c2928315011e06cc1668597045a2e52166c055002e04440188b1516562e2c08a814b059a02b405b8015004a2b922cbc017062e054c18a82ff011e05cc58b8b97165a0b2e6b6811515fe02b40fe8e4684b306cc00b8259059638a45a18b0b151e016c5cd8585802e2c2c6b68af300b6045405b8add01ea00940888031062a0c5c0ea8b4515261606166857d85620da40248523853a11be6c5853887ab005c5888b3b00b60622165ce2d04b206cc00b808f062a0c5c1ea8a9303aa054c0d3822c84b3026c0518258845b015c17f81b3002e00c404185550c82173c0b98b19158605846b68dbf1601) (ReplayFast.packedGroup 6 0x179c2b48231160216845ce423185620746253832c839f00c45a38b0515da2e7c02a802501ea38420c7c01702222d6c57a82d3166e2d640bb891882ff005c0188b0d15de369c58f80a1061e020c2a885550ab2194432086090bce173c317817f16d209fc58982ad053a0d7c1b484151639060e00b80311ada2c346d38b1f01420c3c04185510aaa156432886410c12179c2e7862f02fe2da400f827f16260ab4755417f802e2c7c1878b0d014214341898b19096e2c743d5817882e70c542b6406b811e058400b803100d601d403f8153062610545b4840906be09fc6b6837516262c3458a8b071706009c0b68523009501ae0b08ad3011e017c00b806b16a62c5459580a11ada04540b680b7087901ae0b0808f15a6054402f84cb098613240b98d6d022a087c00f82e100d60c4c5808b2f173a0e0c0fe836912c505ce5698151002e00c458f8b0d160e376c18780a102da2c4c1568b810a5a002c0af4151802e00c418a8e8d16d2007c6ad8b13161a2c545838da7004e0ab4050816d009614e4328855101060c0c58c408f82a22e2c047817302a2005c0888e29172611b459f417382a205cc6b6817f026a2bf20bfc161011e054471c817300b6045405b82331ada05fc2b58b5282ff023c71c815102e636e421c8b9282a3023c0b080170222054471482cb1ada08cc1b382cb00b6045405b8d6d16c6390c018817f03062d0457f8ae700aa009407a80830aa2194429c8a990091060e6b684c309920c645b1803100ae020c2a886510a72005c0888d6d00b6045405b8d7f022e0f440e7818308da0b320bfc2cb00b6045405b80ad1ada390c00b8111006205fc02b80830aaa19042b4818f03a211b47428e6515d907460188add0b022d120c7c257160905fe0188b4115fe2b9c5cb805501ea0da416c416796aa2cdc2368b5e82a3023c0b0801702a235b40b38153081201ac1e8416782c2023c71c815100b6045405b80ad098635b411984c902ce0c640478e3902c2054402d8d6d0466045405680b702ce390c018818f01061554320856903a2023c0b08e3902a235b426584c3043e36e40bf418f8992130c1c1844f00ae2e6457f8b971bc20da4397417f82a2016c6b68233022a02b405b81671c8600c40c7817f06222d5402a814b1bc23a520b3c095031208c20a8c4c3089e005c58f8b070882005c21f8b0c811f023c2b68161011e05440b9805b1ada08cc08a80b702cd10f657e843d15c9059e5698b531656102457e846715c90546047856d011e05446b6840902c208cc02d8115016e132c2618ad3043e059c0dc818f16aa15ae5968aff15ce119e0b6843d83fa03d42a04409802e130c2648153063310542058410846736445a8418f850a0c2402b8ad300b6045405b80ad1ada00c404185510aa6155432886530c8214e429285690b0e061c0c781d195e22b6c6f58e64831f016c08a80b7015a35b4018814b002a009456f8ad702da07f46b7418780b6045405b8d6d166e2b7457981871641059e02d8115003235fc6b684a1012e062421a809902ce04f4208416795a6005c26184c902a60e0c0b38b55165a2bfc5cb816d06d207f443b41678062015c18480df16862cbc74c8b5682a3023c00b8b170ada0a141848161002e2c340ce80a1160e05b40a881b91616052c0b38411031e109c58d418f8822105c20a835f002e00c4159829d087a2c620b3c017160e05b40a881b91616052c1848057033a0284088803102a6020c6ba8551086a194424b859f0bce128c0e88b1902ee0ac419682c91359054614280170222128424e845916320ac40c782c91139023e0b080170062023c049809505fe0c5c116815302a235b408a80ad016e0624115816716a62e2c57e8ae500ae03d404185510aaa194432085390ad2011c0738e571655059e04a80931b3a059a115cb7b1c7e2cda0e7c22d00622b745798b43004a39a20b3c095011e05840a88115031202dc0568d6d002e0c5c0a9822d05fe00c4569822b00aa020c2a886510a72073c0b38b55165a2bfc0c38ae6839f08b45978b0115d22d5c0c3c0f5008d059e14282ff02c22b4c00b831702a608b40188095011e054408a81891ada02b405b822b00aa020c2aa86410b9e132c261821f02220ac418c8597053a10d46c281cf05a5054600b831702a608b417f8095161a2c5c58c8b15033a05420b0c017022200c40b081671622380c548805b022a049400f80b715c603d40c38055034a11b45bb82e116ea0bfc189822d16f22df415881371ad1061e0b383d5035a2cea0b3c1610a1e059c0c38e29035e1774165805f05ba3a2c5bf418782ce005c0c3823300be0b8458a801f022908ce0c381611c72059c00b8111046617740d68b93081235b45a08af3026a10e602d8115016e02b46b68017022200c402b830b08da2c8456e8af301ea07f4073856b0c5a155c041809b079b36445624311802e054c02d8115016e02b46b68031168e2e841e68055062215ac31685570872020a0c3c16102ce005c0188187082a0d7c233805f05ba0b84171801f04fe356c5898b1f1bb6009c156830f054a14062e5865108d7171414b446782ce061c20a841102c2130c26482331ada102e213837e8467389c1654187898605842278e3902ce005c0188153030e017c170801f04fe356c5898b1f1bb60ab4187829f0ea2173c3208555045a))) (q (q (ReplayFast.packedGroup 6 0x4c40d18252860300d41e740b3816600cc6c942e18a0a0f6216fc4e50a6501ce02c807280e3016403841658076059216dc05f05b50b7602f82de82d300ec0b4416b807605aa079c03901e501be02c806e80db016403640f1807203c2077c03901dd044e02d811285a70c0c5c341538262054a166c017156d0b2e00b8ab484af005c5584233802e2aba118c017154508b600b8a9c8457005c54d4213807235f2023c0a1008d081628e8d1481db00e407641d5826200d40fe8e1e839f10a40e1c42b0a2506de2138144831f109c0a341898c1216da0c3c51104f9060e65281fd18e505fe09a854082fb16e42ef41738a8a04963288576823f360c03dc17300f6005c5598aad00ae35fc08f81171b2235b400b8aa7153e379454d8a9d033a00cc09a802902fa01942a386530aa6049455a417d802e06346dc8aa482e705cc0d7803b00f635b426584c30156382c10c827903b505ce03d8d6d0996130c10f8017155a35fc08f8d91020a08146b684cb02e607d20bac017155505ce13c8185002e143c5518ab3153e07f416482f9129d01ee0a8811502ea01ec714817b002e2a9c559850d157612dc0b9417b837a05e601d8d9c82eb05e40ba8017156639ec55d4179802e2acc03d8175046a05e40d78e0d002e09e45554179802e2ad4055850f15360be417386e9132a348c18b8b7e82eb01ec714807880f701ec0a8c017154101ee03d8115802e2ab203dc07d00f60454294850d02ce12dc0a88173802e2a9455a823508da26e20b3c0171575058600b8aa682a3059c71589ba822b3a3400b81151565020e2ab8082822b01ec08a4125860237a208acad30262014c00b8aa3156a2a945538035014a0c0411a814b0106154c32985790b2a05ec0c68a9b00b236940538a9d00da02c408b810a822300d42bd407b9c4e01ea047cd8700d101ee03c807b1cb6005c2618aa3155a2acc55d823508da113c6b58ab080f738b400b8aa1062e005c03e807b157101f600b8ab280f701e41e980171cfe2ab203cc017154901ae0d98e34802f01ac6c18079002e0494035407980d6005c0dd8265041636840358017037609941098e2900f236bc70782ca802f01ac03d805f002e35b408a801f05c202546f1401780f6017c035801700fa34ec585407d811e005c5868b0702da01ec58a807900fe01d403e806b006204443b78ddb1b8214b41588b18822301e403a807d00d606fc18a826104ca127413381f7094605f203dc06b00f6016c69d807b011e01ac00b811102fe1dbc0b38d9100ee0544236818d159d054602d8115015a35fc08b8d391ada023c03c807515ba061c579802501ea38ba040c62d0ac501ee047806b002e2c1c5868d3d02da005c58b807900ea01f403582cb161606fc130826504ce07dc0be807b0946162c24c8609086a174c58c8e9d162901e60358079045a02040c1812582e6168a040c07900be020408a801f05c202540b0408180f2023c035801700622c1c58a8b0d02da066c0a8876f061e110469e8e3c80f308b403581250376099410982611c5200ec0bc80810312016c6bf8d39022e060c2d18d910276025c0c78079033201dc56e84370b0a070c07a877480f301e400b811115be2cdc5638b5316ae009407a81750562388a0c7caf503322bca0c4c06b002e2c2c0cc8e1482f301ac09281bb04c200ec018817900b635fc08a8d39015a04ec04b82ff0312020c02a805703a9062603581bb04ca082c0fb80310aaa19042b481891c4a039a0c4c06b0376099410580171c01060e6c1806a82f301ac09281bb04ca082c00b8b0e824b01ac26584c3024a05e46b682331bfa20c4138821a82f3028403580171c2904960358125032e05e46b68de282f301ac0cb8261002e2c1c0cd8dd916190496035812500b634ec0bc808f00d6005c088803103061dbc0b3830f061637bc2468487167e05b444681771ba9060e092817f80d635b40df8de282f304940358161036e05e402a8057168105e600b8111011e01ac0928161036e06fc0b3876f0062020c2a886510a72061c236852b165905866b68de300d504960478017161a2c5c583812506022c62092c16d002e2c5c02b806b0062020c69e855505962c2c32081bf0b0e3774132408f80d6005c26584c30362098413282711bfe086a035c017006205840358b11169e380c02d8d6d022a08cc00f80ad016e023c5bb82e105be2dd404a82ff062a0c4c17183d5031239d45488b7d00aa04dc12b8082811f005c0358e031622016c08a80b715c603d4056801902c208cc0888057011e2c9c7148b3b045611b454881bd02f2049409b8e0f16f904960188125010505e61848b74824b00c42aa86410ad2395c073408f80ae005c0358e031622016c08a80b715c603d46bf811702c208cc0928b4f008e14ec329854716f2364456582e700cd01ae0b080170062023c02f806b007638a4115817302f201d403f8153062610545b482dd08120d7c13f82e31ada0dd45868b15163e2e0c14e8b190b960e04118417980be005c01884c30a1a13240bf8b9316a62c5459f80a11ada045402a801f05c20b7c17f831305c6020c5c684b717220e0c2a884a702f2194453085e708020cba0bfc05f0062130c264818302fe0454119801f015a02dc17082df05fe0c4c1718383031e073c12b808300aa01441e64257806215442aa86510c82) (ReplayFast.packedGroup 6 0x13dc39a450b8d8a0f34353850b0cde090426885070d161a5c33483df1a3e19141e7847b0d3119be1e6850b0d3e19bc1f383df0e3d19be20b82410a0e19dc1ce866e8cef19dc23d87228cdf0904268850700be01646888645079e120454b83fd05f1142e20b824109a2141c36e868f0d1629b436783e707a2142c290866f07ce017c02c84210e2a0ff436586d506721c3c1a4471587ce016402d812d01922a4c36a46a7822e105c353470f85d60b9461c46a7810a05121e6c3cd0d891a861dd83548d27191427a43cd879a1bd2345c05900b60fec06d812c8d070fcc1d7862e8b5312442048e04879b089c3af89b9079a2a6434185a90d1609e413986a1020e1a9a2d4c05d011a0594042805903e609e413981450d420fd42d486930e2a018c3878ba502da30b238ac05f00ba1a3c39b86968d072a644dc82270ebe0f340bb85a9010a016402d81f30d321a0c0a283f307ea1c8c38a80cd00c6303a54cc6190e211a86046816500ba016c62f8c871916323c5e581fd02da1a82388c27b0a251c3e02c805d1862046462346938d26041c388467380be016417c45ad89a216b230fc1770eb11866046805f04ca01ea2d4c5a90d310f3609f86190ce60ff41e64619811a0594120850709a21204387861907f619dc139861f073a0d9c70384f309b61b9230fc05f00ba1b6439a87370e89186638784810482141c268805900b604b406480db0cee187c33e86d9074a18641b3461f89a20e741e883670a16187a33bc4d10cee1b3c39085a71a3d1c3e02c805b07ba0fb41f4812d01b61c82339c2410a0e134402c805b0ce61b2c3898d1f1c0e2a5c1b383dd07ce04b406d870e952f11ec38a4a9585920f5a549c39f15230ce41a54a8f866e0e341a5473782ee0b246608c6903fa32621e6c05900b607cc096423d8a0e017402d823d16120f322d4c1070e6d080e26d82028a6b16bc2d44203840613cc29a864e951b052c18546dd88f61b72541c023009238842b54a67847e299a536c6cf073a1b62533c4db03ce09346a64a5189ca13fa4dcc01d01d926d6046808503bd26ce29883808be317c41b346418c820d224d5c64f09e926a66288c95023230f24cfc1b51cc52656055898d035e11440ef498d835e398a45bcd0907221004442c5ff0c1a1072418c0550332381240ec42708251eae22082a28eeb338c15b8cee8edf0914135473980720df2399c2e705ca306a397c4ab0e3714c432546eb984603e4606455f81a2157c0244663814e30822a6c18d00ca153432346618362076a32fc1b104c5197629083d08b2700b42c942d980660b6232dc4eb099d078e054807083bb078c04481dc8cb304a42894657866e0e1c1a546558a2e144a329c3f30a2519461f986068c930fcc1aa40b7816e044a320c50b07a118fe28a85128c770f7c20e463989da0e0a318c33d06b118be19e83568c5318a41a5462d8a32144a20dc60d083518a6285864d09e517c62f8834a8c4f0f642f446258a36144a310c60d0c1e17bc30fce07069612f4279461d9c2609aa30cce071a2118561ee85128c27169c27946099c0e1892303c51d0a25181601a85d31b9235dc534800b02bd17ee02c8e9a8633123418c45f59a52156a2f6cddf0b9911be14f846f0095179601382ad053e11bc02445df8186044a073c13503fa039a034c09f00560bac03445dd80b204b22edce370539060e0c18cd48bb3358c0ae45cf80460adc17580491c42019a2e5c1b104e2083412e45c7836612c40ef45c587f2144a2e1c2350262042a2d5c33d0b551706140829c8b730d7c07745b787da0f522c5c3170b1516d60df8d2e8b37166c06845b185d6019a2d2c4fd0451168e0448260879b379c1e645a18aa239f429c8e370096001c14e459f81d2166e2b2855c8b2f0da407545958aa23a8a2c9c34701a5162e0df849e8b0b1614076458785020a7a2c2c0bf03e916060998550843b0ce41488348842b0854263821c8afb371c14f408f80a2023a2bdc0351ae915e601a85a481bf0c2406f452d806e14b22bbc0551c3915d60518af8892b015c24a4255834e09522b8c0371bed15b61818ea08ad701446de404f8b46013a025c031009501260188048809b00c402644758a0611d2239c50308e511c6281847087af14141eb410b80a6042a0aec03502b901a60288068821b014c086410f80a6043a14fc037053d0196028806485a3015c168429d806e0a72152c03705490a8e01b82a282c700d40b1415f806a057a075c03301d503a601980e881cf00cc07342cf80ae0b3a033c05100cd0d36269834c8697134c1a5418180aa060216ac05705a913d626884f487b714141ed423d8a0e08f211dc507047513e626884f88693134c1a445699a1e20722b1c6490c39158632485fa8ab319242ec45578c9215c21e7c659079d155632c859a8aa719042b045518ca23902185c6510615151e32886288a8319442ed45338b861702295c5c30b6114962e185928a47170c2ba45218c2a184a288c6150c09142e30a85f4898318e4313448d8c72187a233c6390bc90c463318310887f198c310443d8cc6186221cc5b90c6110de2dc85ec8813182431740158ca600521ecc6530b8d0f56330850a87a3197c28543cf8cae142a1e6c6550a150e0632e850a86cf196c28543198c7e1302188c63b0981005629280148617148400a4253846a)) (q (ReplayFast.packedGroup 6 0xe400d809316d200ec6f1807a8e37134468f423d8a2a08f238ac44102bd1c4e1d883548c6b187c3118635095503561a380d48c13182427944ad895a1c6c27c470f8142057a237c4cd0435057e237815e8e0b0c5c208467d829619f236bc3f306ad1a8e5058485141d189e3fa8045119904761f2811c8aef146c25b452f818a356a24cc3130821125e05581da855f125c04a8498852b0ad4175802b013e0c0c14082af0afe17346e483d90bd60a541cf832a855f0ad4175802b013e0e341c982950c4e0caa12ac4410aed034e12a80d300721a8c15682b118fd09562978255055e1c1421486d703851c1627e82a707920324153808709fa0f2c19e835b0d3f0fec0a2469987c20ce41a446798c8a0f8419c86788cbb19742104647836e38c22ccc6470b3220c2340c27104c519e62f78348855f14bc34080d30cf20aae15582af17f519e60698bfd0552302233ac4cd043d095606982550e09167e1548be48a5704dc1b480e884ab034c158868481a7034c297868104a9126e0e58361848a09ba12ac03909363202069c52f17ce0d8406941b780aa052c00a40d381a6300401c8bc3015e14ac5ff86dd00722f0c1398bf3026a00ec5e9827917be066c0fe81b7014a167c6f6825500a22f3c0908baa8b3f024c1828411180514ae0698c01085606dc1fb852a836f00ec5e980391786021c00c81b70286300c13c827317be2fcc5ff80a5060a09540898bce81a7034c1a38bf681a700e45e180f701a62eac043806d00722f0c07b8385019219d433c83fb0c5d034e01c8bc3015e1a645e7812f0b3e034a34cc0191ab50d8601c8bc306be1a6460083610d3e300a069c0290232034a34fc09308291a6634c8257039d042e016810a8d332f9c1af82a7010e1a64600869f079116ee1e5867f079114be29785bb17ce1c165f282a917d51a8e01c8bc105522f122ddc52f03e616ec5dd452f8e0a0adc29786a303e63162351c705056e1a8a382c52f19ba07cc629452f85620ab462b82b1055a07cc670432f8a5e0cba37ac17704711b9620087308db3136427946d78126024400d8b690eee01ea36ac14b0af51b2e048808703c11b1e60282e9175d053e1f08a90829b053c0a683108d5717446e48d3314d2002407446a9834e3732353c2b319c91a8e6728685855a3382340c0f50d1119fe19e867b87f20d6a338c3fb1b6119ae3368be6844b089436e452d82b6318a237c013000a11ba112c227044914ae12b851289370adc63e42258a5a08940498091007619c4231845b0d0a19fc3358681093614aa335c52d0d8a19aa338c67108ba19ea296c6c50a5916ee2dd82b1056e314a2ddcbb905522eda296c2250a5a16ea336c2b1056e3372296c52d0d461aa22ddc5bb09fa0894336835f0d4e1aac01d8ca08d57028c043803b00720adc0138c63194603d4181828118860a740a281270b9a045c6178ddf0b611a9e01d8bd08cdb1a9c049840c8b771aac2dd86cb0ce116ee36e85bb0cda00ec22d86cb0cd61b1c65946cb8dba089c36546ab8cda08943638c0b0562341233dc67b064e1a12351c46108ba1a8c19386aa8cdb00ec36286dd0a2e089c27f8a510d961b1c27186990cf219ac3368363195d1b16273822302e51a5e0e6826e8a5b114c22e852d0d2e0c9c36f815b0e99179614085e48a5b114c230852c844b1b1c11246a5977a03dc5d946998d321a9439583a90dfd1a961c983970e051a6633d8671071e19e234bc6d702b61d0a112c6991a0e00e41128c828cdb00ec01c8c6708b619ac1c986d70e86056c354466b8cd61a5c3364225844a0d8c681422580721a641be86d50db21a9436e82250da209cc36246a58d321b5436c803906fa1b7411286790d4a1b44022815b0dfe116c39646dd810e052236cc03906fa00ec6598bd518ce03e433c46d58d8e33c2367c72d0da2056c35246cb8126021c01c86cb0daa03e43678c788dab024c0438cf30d9f052428b8a5108251b2e04980870292145c528841317dd1a66363869881d7058c2c480ea8d8f024c20846c580722f240fe8bf48d4f021c01d8cab0d3f089c0a4469989fa33c234bc15b0cfd14b6363815b0e0905ce01d803903d2086a0afc52d02bd042e04f813302320f4c2d88173021515fe14082ab053915de0d4815e8a9b022c0a4454b81160224250410b816204640864003846a06342a5810b0006003c2a6454b8afe36642cc854b0aee0014032468f87a6043a2a6c1990a9919f60d081628cef187427c466f867a19a627684ce85e7092424080630702119c179465189da0dea30fc485085e11c230ccbd119420ab4651452b890a32b2285cc6b193a07f466241838dea060c362813f0d3e0f343a081070c3e017402d8c8c83230fbc0668a8e8307060c0c8875e84b305dc6614183810a051429583fd079a142c37289b9011a017c13281830eb209643a0452b8a2e186428943b987722942285c08d02c90ede26681f4847b0edc52841918dca26e430c83cd0d8a142c334823d0d3e0644328873483231344046805900ba016c1f2810703ce09042838c8d185631840c883d50a5608ec0fe8165191108f6362850b079a19a434f87590e4e05dc23d81e70482016400e805d07de08f4619811901ba3122334c68b027e017c02e866907fa1c4c39a874502ee0b2465c4669827e1c8433e86d909b6016402d812d0192) (ReplayFast.packedGroup 6 0x49c09583cb00e2144c1668d1d0986132c4be838703ea0dfc139827901da01ec00f8a9116d11e961ce87a4935b2bbc51842ed9512285451882ed14e9184e2a58576843b241c4968ac709e619142f7821d151e0904309421d933a26b44c9821d132d26165b4807a85b70a2c16d432986520fec06d835b06ba132419e862d079123de077821a8cd319a45808acc868f2fb4666816d19510ca62518a290c5a14a403c832903e605d2194c2cb046608b419482cd056a0d1c4c289f502ee23da194c2cb0466105c09e8427078e01c4169835f05c6095c14082a9053a34941944ab7837e1282514cab714520ff417a854d16d12c0e5818932930326fc12689768f6f13443af466983d219a212cc9c913c223cc4ee87b7138e260418e8258956f007c55b8a28961311ec4634ab787fa356c0938ab68cf31edc33c4ac9944a24242df88a4948729945218ac90d312c1e548855a8c830914240864095ff0904122898081af008457f80d695f713ac57d84ce81af035c0fa49f993f224345078a0b141228541f3850308f6135c5574ad3804a0122561c87f111a093444c4abb95862aea1d3c3a713092b3e5678ad2960b086c06084ce96072a240bb89be960313b43a24a8f91c624cc4978913123a24ac46b81e709a22a3a57fc1eb00412bf64718925126623cc4838507047e285c2688ac70c25082610484ce8d27134434943a187420e6a57dc1ed00412be66ac807a95eb33bc6768ca919b2339c5f68cf5192a06a4220813101bd2bce51582c914c92bc611f8aae942f0f9c50b42ed88f20bb239ac24d047e1cd2372c7490dca1cfa316c3f70c591d361cd8a070e992a9e55389b095df28541488a4e8f6f271c4e4829113990e6e50a8a4f073629fa33cc9e513be27344ec86791aa91cb639687b695db1f8420087de95d7139c57540b9817202ec2674aeb83da085a553c993132e267418e8aa695cf136426b8a5a954f0a441cd8cfe943f0fdc30343a38fc20e8c50245f5954e287a17cc3e10fc10b5e17c85f505ae34c21d0cae707420e943c04ae791ee0eb43c247cd8f9a0e841d287bc8f9b27d41d687d08f732b9c3dc83a1075a1f323dccae713f20e943dc4ae787160e544fc4ae595ce2bac57249fd95da1fbc1d1838d13f92bb651a87d1072e27d2574cae915d61f0c1c487de95d70e8c1c68a0095d327e451c83970fa92b9e51b87d3072e27da572c7c107121f72571c0ed06fd25d626d89748d73034c35c4ae18112098a56fc0e518ed1cde242873695bb022c20a419d89a20672559ca2d156516661cc87e6833306642cc4adb845207d256bc3bf14092b56022817095a729941f08a4295a3017c6c44acf87ce0f7c51e488588020f7c1c988851a11286607a8c6c93f7039402281010842185e291861693e310bc26f848502b6111a3dbca1913e20e4c3db47d78fae27ec1c687ba959b0d0c0104acb862e103254ec1cd11c928ee1d5832287ab091454e83d4945b0c4c2ad4a25863a10824b6c1c9095512b6688896c86470c8c0e484ac9437088c6a947d787120e8c3eb4a19871e0ea43e6490d938e091447e4633863a28b2235c1cb095510f621e863286170c2c2354349944a2862176c33905920e6c148831d06920bb423385f291ff23fc2408479121923fe50d847b11fd28a605380709433286450bc3e907be285a50cca1907c628ea496c5031259240e514847908f6240a514ca290902247a564ca2b05222822503c39d07420e943dd474d94860e9c4fc4387940e0e1c3a68ac8940f2b345658a06959b28cc520839513e52b2e1c583a113f505fe63b8ca917da33346288cd9034e07f407a80a102fd281e503838914ad2b2651b838f13ed2b1e26d84d712dd2b16077821488370c7420d4473885e12142394ac387560e441d387b895772aec1cc83ad13f52aee3dd83950fad177602d85dc9573025404581de956f04b4053814894df14142818a6e920f241c23c847b1211241e4978481145d2416482847b08ee24c220dc4010836342223ec47d08f211ec23b8906945b0ea432e492d8a0a29c2320c5050c812416543847f125d11f623e8a2d090224b223ec47d08fe241255ac5610c012ace0768382956301140814aaf89a2184a556c4e9099d20161f8880495572aac51583f110b52aae1f483eb1095287e51e83e3143d2a4e549855a954f0f841f68a268c830ce43204a2587c20fb41f38a24954b029c0364aa387ea10b2550c43d0c852a7e275821a953b14cc2df464189a6190254dc5f70a46040a54cc0e5152f17dc29180fc9527025404581db15230c5425b4a8f86721a4a536c1bf096d294620e8d4109e526e6069870a8f57034c384419d89b2067220dc5ff08351a4e281842f09ae18f4349460989ae182430f4777817a044a3bac52108411d7e1e7864509f11d66193865c8e5b0e7c396474d87220e9c4f84745868a133a3a1c7670c171dd45f645fd8bfa182a3a0c48514891cde14c84448e6b1874688438787360e741c389fe8e5b0e6c1c387b8833b0e443094003833a000a179c3f105e503561d58676805b00b406a40df8146037a08ec243023906de01a81b68e570f84549468f82661a3a391c30f0f5516c604f85b08e4306c46e145cf813e173a24ac309092915c60d285708d430fcc350461f88ee187a32bc3e70cad1c7e05e80ec8ad7026c2b5401b8122))))) (q (q (q (ReplayFast.packedGroup 6 0x304c02a81af182a06f46138033032e029418384a70b51003e09a803303fa00245348ded0a4e003c0b140098012002c075483183760bc4608471f86be0da42ca46d5860e30820d1c055034629a2315cc17041e30420bcc1970336067c6088179184d17861388c168b2b03c4606454784f2305a24cc0a3009510261588ba283170bc460880a50a8e179c3158dc908120c3c01b82b10662062c21a899f1cc6304c0dd8831183204d46068169036f083c60b418b85620c3c2b68e9d0546062c60f8403036e3092247c1ad03b5082e1058c16887f015436a443998420bc65d181a9814a06a40b682b10e2909561818c2083a70294610413d83a630640988135181e30343bb813d0931074e1898ab6836f129c0528303036e0a7c6e485eb0662105c24c41b784fe34c20ccc71f182d062e006819f094e029418180371cfa165421b84390662123c1f4828505020a24009800d014a0c0c01b8abd157e11e417885e108ce10fc1c084750316074c11f8198807b0c3c220814b00aa06a401a8255053e17342e98dc91aee15c40fb803d0e3e29a201ec03d036e02b4076471f8e3e303c0988d711831102e20583828897112c2674b1b96362ff41588cfe96370aa41568c08963303746a94b1793be26dc126896e962b23cc589c8d7049a238a3c8c79f1ae61eca3c2c7850f212c463998c5695072a0c62d82e918412a0e17582e5183d275e04d8a828afb07dc2b8401185b215f4008829c934b26944b1824d13ad2c3e4e38245048e203a586c33d15590d2e19b838b06952c2e19c80cd069508e66888d4704712c060bb8afd80be016402e805b00c630d461482c9020e1bba57cc5190ca519ce1fc867295e30fcc1dd835c95df03d462645dd810a05241fb85dc811b02341304aed8a0611e41f883ce909f213c1f3885895a321541f58a64959b09241f583ce959304d407445838146160a1bdc4db06f51f9e57687e6843f13ac10f4aa784362c1433780ee8423133c22781bb0422059216bc31705ad2a5619d8a949527136c27a498987f60d6a389c33d0e251c561878714930705dc4c182c913111aae04d804a89bf137c0ad86aa8a6f08e412685369523134c1f783ce951f11b43834a6d82da3192528c28506120a7a521c023009108ee0f3823a945306d40b24a17817a03ba503c00d002615ea4fcc0b501e1248e0de816a92230e9436e463b880218ea485c0db1aa51e16485878b073a1e123c8c91112460e7c3c8490b87560e94485444587f20bf218cc319088927261108d52935b0f9412183ce8ebf13441f882470ebd1c3e0cd870e83a302940e8498180623a222bfc30306c615fa47fc309050a0a7245bc2770a25165e09b85968baf17bc2eb47cd995207f466c40a18142012a3d5cce706d231da3a2c4ed0e611c0e66d844119a51bfe1f3839d14a11b761f78aae8d57079c12682008c8313ac0b9462f87be22da30ec0b501dd16c60198da28afb00cc3554255888215f412a4583856e009c02443a787c60d9a1cdc1eb03e90dee30e84f4823b0f9419c80cd0696160c08e42d78366370a134cc5117da03d463b419d849a09a2001c09d000504b61f4819c822302240a4407d9302279203bc343051901c6096838506f601c406d862f06ae132431683a70f56034c38183910dfd01c6096838506f601c403b86410a320b5c2164077825a04440388077073614642d84077825a044403886410a3218b400b8a930f9a2be403d807d045614a40b38dfd08da01dc5eb46418e9a04b609680711a5204b428c811100e216c63168a9300f637f4297c16100ee08aa096c12d02221b741d3c37b01b617740eb434988220e0a0ebc1d71a160d6a0ebc33f06b504b60968451022229fc1bd807105fa293c1f381d685f713a43a24259997a33340c68c3c825b04441bd807108a213e412c82fb120e04b40f48afd0b6227e2096c11100e20bec27c864d0a420f2c1d382fb025a14bc1a445b18c9a14842d88640851702140a44259822213e4228837b00e214a414581e905fa096457e85b113f10a2e1e582fd09f21934290890705ba0a2c1a443a783e60e9a1a4c3490c820b342678aa709aa141c57845b18c9e14cc32685210b7e22fc2d888a48cf30f9c210464193ba271c4e485b1942e28921d0c085011a076a09dc09502750dee1fd83f70e9a0dec08883fd07f60f7422881d686f70ff41fb83fb07ba044422884f90c8a193432785ef0a4214cc33c8a43159223f42df889e83af19e44d681d685db11444c6421d847e238a0ebc9331462293c3208a748277022c0ed4111827e044428d813a80ef34f403b818d00f1064e01585b08223146c03881110a260f2c0c982cd02c208ac1d0818d0a5201e20c9c4c3099207640eb8d8300f60b34568838706260dea088c12907fa0f7428d8111032609f46a98a6d04c9064e2288221043904461e5812302520ff41ee81171c4e09e413a892d032607d46a981eb0221064e1d0839b140e064c17641119c3603b45f68c95195232f46288cd918ee03d40884193848213440e087cd11fe05dc0c942ed85da2662328c4110ca10e9e61e8cef19c6182c17589ee865332c4603816d199d08763a6821c85db0e741d3421d85da134410e42ed949e0bb453f40e9815e03a2038c3290a3604ec09f807092fb06fc132413b87f6036c28984c906b501c6194851b0276) (q (ReplayFast.packedGroup 6 0x303409b816901d60592004c083181a00240fe80c71831002660e8189184e11040418c0d026e0da459380ad050e00246f640c7818e305460e8189184e110408781f70d02305a087cc1d0106303405681ad0362304c60c81fd021e165a0c4c0c7182a020c6068137183a0da459380ad03660a1c0a68ded03ee07f460c827504b9053600f8188818f2e8c0e98083181a04dc60e8369164e007c0b680c70882309c0a6818980ae2c7c60f414d810630345938137182e30741b480ad05b237b437581f703fa306413985a4818f181450382a4817f307412a81891832031c60a814d1d26014c05f8c110106303409780c7182a074c1058435164e08bc2bc4189818e305405f8c11010630340fe8188818f031c6138019003a06cc1438dc3018e309c0418c0d025e014c60e8033164e0bfc18a83171cfa307c6128c211c6e0ab2105c0c7184e020c606812f00a630740198b27182a074c1298e7d1c6e082c18a8317183e309461082ad850a0da4204829c8417031c6138c15029a007400c820a84a730540a680c7184e006400e82ff0417152c04b41ff862e20720c4c14d03a60a240c481fe829b074c0638c27017e30440418c0d183a06fc0dc8c19182607f412a8188818f02fc6088c1d0416031c05f8c11010630340d88c1903fa0a1c0a640c7850e307405f8c11018e082e21c8c14818f020c60680bf1822053460b81fd1832031c340414d983a0c3c0418c0d025e2c9c02980331cfa38dc7028d77017e304422080ad0b6204162bc816300260a7c0228ba2818f307418780bf182211040418105181a04bc0298033164e02b455e8abf03ee07b40638335050e381473e85b11bda15e46bb8e3706d610e40b18013029a0a7c2c78ad4817f082c05f81d3131a305205fc1050416094c15681b50376304c60c80bf03110ab61058e6284a730740418019003a0bfc187830d184e30940de816b012e07b4063834515b9082e12981bb04160592129c287086a30642268c27055a30741878189031f38a46094189983a020c6068053025e02b45938ded06c6308c1b48c25006638140c48e311b1a170c129811704ce063a156cc1d184e0c3c0418c0d025e014c0198b27015a007c0fb8b29182a074c0b28a291c6239f404a8c131b1a38dc11a8b69183e0a1434782a5054230920fcc681182905f60be804a830305b4050817d800a0572087c5890cf903066f680bf83ee05a2041cc1d02fa0b3c61381bd18220b540dc8c1303663054117830103ee03cc0be82cf184e06f460881b918262c9c0d98c15006a02f460781bf183208d40e980bf03f2014c06080ad158206040878d9901060c346128379099d06060be82cf184e06f460881b3182a2c9c01a81d303f202f4607805303020954718418182fa0b3c61381bf017a06e46078c19182608d40de8c1102962c9c5d18095003e375c1ec818116d2307c60d828505920ab4013829685ab05f41678c27037a304401a80bd181e06cc60a81d303f202540298b27003e149c534830905a90b3e0be82cf182a06bc608803503f202f46078053164e0d9436a82871c610d9605e8c0f02fa0b3c60a81b1183206b46098235035e30440a58095164e007c6eb818108da0b565b48c1e859f0b3c6088c17017e03041078b2b02d10b3e21c8c1c83f305f404a8089017a303c00c801d026604c46128c190b6a1c840dd8c27174630546088c1d035230820becc1d03f2309c167801d003205f404b8b2d18222c9c04c866308121c545d141f982fa07e460c80c1017e2b042258ab6859f307400e801902fa025c0fc8c19165a30441678c270872305460b820d04e22b82167cb2d182205f406080bf1582112c24f84b1046f3054117c16d174505f60fc8c19165a304401a80bd181e014c59380ad157a2afc17f82870666304c60e8469184e0c5c18a8c21184a307c09983d308120a140418a691cfa36646e4817d0d1e04342bd88ff05aa0b3c11782370876110c1b24469887230542e58c1686cb0d9423484928af715b45d141f9817a303c05681f90af636643f48317062a1c8c61247e983f2030405f8ac1089612840fc4723983e1a3c11a81fe8af70a1c05e8c0f02622cb4608803500a62c9c041828998420c0c60e41f983f20a1e5918c2083ff0ccc60941f9984e02f46078131165a304401a8053164e2af455f8b2f0daa38145348d771b922cc41af8c1d08821c8c152801305120a1c2bd816303fe07e460b83111746190c159804509e6308c27e87e8966302f46078053164e04c45968c11006a1b547028d7716622cce2208c1c96632cb46088333182619f40fb80f2965f2cbc27484eb01e52cbe06080bf1582133a596c1b702c92cae5608aad01e52c9e5958c27164e113459381971cc52cae593819702ca06ac60c820b164f30440cd8c15034e30640cb8d80963f0c545b4462b860e06ac53445e1983204d460681311ada303a050c16d014115f62be8139183217846fe457d861e069402a862b0afa1104593457d80aa0694187862b006e2c8c7028d771cfa38dc1588b1f054630341af898d182215f4079462b806e2c8c7028d771cfa38dc15884350ada2c7c1518013181a0d7c07981f702c618aa593c98d18212c8e0518ba296430aa42e04537847e14da58fc369054500360068c13054a10d44cf4b1d886a26322d4c1f702c903ae21a8c21036a) (ReplayFast.packedGroup 6 0x267a009cba3056e003c0458ac10bce267c60b844d09d6081c61384cf03a20b8c16d4009800e303409a800f013202245d1803114d237246108c1b1cc6001660e8435010500060fb8007181a306409a800f01322e8c33180ab182a05b460e82b1000a000400585d90141001e00780ab183a02fc1af80070a72362c0638c15003a30440cd8ba302da363c0048c2106060a74009803302b9001e00480ed1746305400e8c1102da02fc1af800f013207dc0038c2506ea308c159804b004e306a003c19b174605b4007830d0cc610240758181000e176c2c6401d801206dc076400f801e3072008c027056e1262007cc21007a0044608819b174605b40e981a9001e0ac41818c2702be10d400e8c1300ba06e404b8039181a00fc33280058062154453489810b4214e42938005009a03940ae403f826a00fc60c401d802230445d1803d02da066c18181d30562057c21a81a9184e003c00e8ab7183100fe0048ac1025e04dc6078c250b1612bc2898123022500760088c11029601541818ba3056200f40cd816d03a600c4004801d14d21684293835f027a057200ec30317460ac401e80111822066c0b68009026a303400e815d0b1a363c29c80a1000e03bc1af85da803b04d40a64011807a2e8c0358197037a309c6108307094e30740c58011086a1242008cba3007a074c0358197037a309c0da8c13184230740e0801d060e015460b801109fa11942bb84b70856052200ecc1d18362e8c60b806b037a309c1538c21060e02540188281058a00740b4820f181a00fc6e4829d06be0da440e8c24803b2e8c0188009158210d42b6801d1b9200fc606406b984200f45d18c1d0606398c21a844d184e067c253818b092100f660a8105183a03045d18c2116460ac4181803d183e3a746e485eb00d6304c02e86ed16fe3044062813b09461ccc19640c5807230345d1810901be069c0624109826a0312035cc1d01822e8c610803d183e3a742e98d7700d6042460881a10cfa043c06f814d83ee06646064109983a03045d18c21007a307c74e85cd134e04140bd8b7f184e016c0d2846d092a303c06f81090ddd01ae01e8c1f183a2e8c61082b1020a01ac60881af1cc605ec5bf81e108b22a3c613406b81822e8c0d080df0cc2178201ecc1d18420c0c5d182b11646041406080310012017c5bf8c11007a151c09d8c1303c201ac0d88c27183217840d18dc90a4e0a8c2b8835f027b07dc0fe859482771b2c376410f86062e8c5918031182e09c460c85e103fa068c293867c807b041402f8b7f182230740608c17007a35141388039183230340fe845104421b6a01ec4b1184e308425a8ac10a262e8c2478c130afa309460b830305622c8c0608c1b0502179401e86eb08460522082c547027503ae1588498818b09d460c40c18a8e01ac6138b1d1666304205fc00901dd020e18182a90b0d003e60e8c11033600dc59182ff00120bc46138315062e307c6128057050a10240078e050aa229a46bb85391b920a7438f81f70209003e0048137181a003c5d188ff0ba638dc6bb8543006605f201fcb23037606d40de8c191826309c09a80550c5500ce0fb80ec8023308c1598d9b02d230641078c0d0dd60d8c09a8010803b03bc076837306ee0822007c5b90013307412a8c21018a003c613814d00123094143803f017e304460e8083181a00cc5938019003a0b5c2048ba3182a168406085d31c6e35dc2a1818101c60132060cc1d017e3044204801d0032003c6138009184a0b5c60a80c517461c3c21a8083181a2c9c019803f01820a1c0a685a1062e025c47f813d183d03160078c27017e30440048c250032007416b8236801f030400c80c5182a00fc0418c0d017e30441438b27183a11040078c19003a370c13a813a818b307405f84391821030601f80bf182230740418c0d164e0a1c0608c270882003c60c81b1182a20c461040c1807e02fc6088083181a2c9c05681bf03723064609813503fa106201fc287183a020c606836318460d7c05f8c110012309400c801d007e04d460c842703fe2e8c61380c1184206a460a8dc304ea1532060c095103900fe05f8c11183a00fc60c80c1036206fc60a8439184d03061af80c50106303405f8c110182305c07281f7007e306460e8033164e29a429e80eb021e08bc0fc410f817e3044593843f1a7a304a075c15b053201345d140c1983a020c606836318460d7c0048c25018207fc613403f983a020c606835f017e30440198b27015a07f40608c27029a29a471885b10a7a149c0758299053600fc082c17d174500fe05f8c110106303401980ad02ae005401f8ba281d7020c6068b27015a16c40198a690a4e372405f8c11020a3072060c0c1017e304460e8083181a00cc5938441018a29a46e4852702c6004c14f80c788123082062c009184a006400e8057183e0c4c56e8096818300246128095082902fe05f80c1010630340dd8c19026a03aa060c009184a02fc0da8c1300aa2c9c0d78c1503a6020c60681bb183204d404a80ad0542030205fc0bf181e031400f8019003a2b040b28afb1cc50036189840c80130024608800d037616a40048c110106303409b8c1d06d22c9c05682871bda01540c7400d983230740568083181a031c2cb856f1c6e36d40048c11026e0da40198b27050e37b40d1800c818f002460881f70106))) (q (q (ReplayFast.packedGroup 6 0x313c0238cbb00ca030e08c8c93013b044c06181f480cb063404e8c4f005231d405780650a92154c00980d081032a94023c1bd189e2fac0128d53022e31d400980af034607440688c930aba02042b281250a7e070465381d5008e335c32f8cca8383357c5148cd70b8632ea0d1cc4f004a045c05780d1010214fc2a985490aba00c46a981211876014404d81a300ce07046658ce11c4e386c1478cbb151a329a0e8c1f503d613346a98117189e04fc0768c75015e076c6498121187600a4068855d0102159429f8beb03a2074c0d18cd70d4e2b24677835f13120f0a0edcbeb189e02bc6a98117004a03442ae80810aca049429f81d319ae07542e18ca7145232ea0e9c2751996011c6af8ca683a330ec5f5809b189e00a408b82a701da2fac6278c75002602bc2af41c1815e027401480d10aba154c2b2854900ca063465d8e291a7a329c0738cd6837b07d46a981eb01d906ee1c48d3f0bae0af20dcc39f023906ce0d9853509bd06de1d48ab0836b2a2c46681cd13c906ce126823a8363136c4b141af88fe11aa0d6c3e11615015e1fd80568353089c2ee41a7860e0742001c131000506961818b208347026c52141a180461aaa0bfc34702fd066e0f68b0483331204191419588fe28ea0c7c7b915c9062e262846e8017002c58d82b30555002e005818b05720ad45ff418b99f60aec5fb400b801633f20c4c66b19c906061fa82f482fb1464551417b88620c2a0bcc3fb0e25058e26c86fe82bf134c2f8415d8e5e13d20abc24908fe0d9a0a6c39915bd052e12383668017002c680413d950a2a2c2428a8880c7092403183f10b3a065209dc45f00e104be51c83a50fbd04b639687d713e61f3c1cb8a3282370dfc05a8ae2821f086431b821a8213097c66241058a2e089c1dc40f786060cb2075c3910db1038650a8a090722280206fc4b30a250316226892281830304406823f101503061228241105902fe124824711d902865fd82e717f101ae12689c6801305dc004405787f201ac0508057017e03041648a7507662952060c3f900d6015c05f83f30182298c53f83b1142a0c7469a855b0c4e3012060c3f900d6015c05f835307e60efc1d98a1b14b2280418e87df028e089c0fa81eb01e2004a05fca310766288a02bc06b06a60fe41f9838500ae289c5188a2b067610043e58a1b129e0dbc2b0860f0c75015e1f980a100d6015c05f82c9018229fc44287f481830efc50488850f8502fe56b8a7480af02841af805706a60fcc1ee8385054e02fc06083c9018a299418e8a1b12ca039406f8227028d037e0fa8c75018f07ac07840c585920cec0628401080e101453b80c707b6041c4d840c789ba0a64217874b0e8e11e430086030ab215842b184c106e211c423a80e1034a22fc02282bf0582112414782930642191a062c33b152a18042ff85610c1a0db453b831d083d03061c2835f0fc21f9c3f5833b152a2ad41b640bf87e60a9c1af845307910286035805707f20fcc1c28a7b145e29c454483bf0766283c52e831d0802107c30685ff05c2041c4dd406b80ae24b41fc83f307ba13440358a7b145e29c4050860d1376241c4d640a1870a289431d8a0f07622972035c4d100ae24b41c2806b017e13e470383f9125a0f74050890706cd02fe16487e1059211e41f983f915e613441a983dd070a02fc4b289c913b2091c319812d018d02fe16483dd08f2136c05f8aae80d70fcc1fc805700d6030423c892d07ba0e140628a090762296426c8aaf07e6092449240c5925a015c03583f307f2030423c83dd070a031406f83b10f6e092448c40df870a0d4c23c80df09b6251c4e4875f138d037e1ee8aaf049223f2063ca0507622952062c4790c5e02fc09640c1944e28ac4f783b10c5e288a035c92d07f201ac483838507f2289c26883dd01420f445578511097a0f6c083899681430fe4124890880d71344496835307ba0e1423c80a1063a01ac32e80bf84922472050c3f301420c7c53e847908a229dc49284d707ba092455740a188f20fcc1ee80a105de018c49240a189a2178c2338e070702091c4ee89c9095901ae49683dd070a0c7423c84d101420bbc05f84bd00d613ca05fc4790cba046c21085fd1a25028623386110841015e42f83f300ae21941fc884b10aa0b2442d80a110920ec431788528143015c43283f307f2212c42d83dd070a0c7427c806b8eea193202bc3f91096215416483f310b60f741c283bf0766212420d8852809b09140ca81cb038e232a025c39d155d010628c8d14807f09341bd403d897a12ec1f785f0806707a43344027875e0cf4324401d83d2088413e8995042d004e63a8c4f01ea2faa008c2690022310407d8bbe802303e407b8bb4801f34d4209400b96360adc600400988ee11ca003c84f07de0fac5204005835e386c4e481da8003003c0558c1502f20a24000800504e6305a002c0010b46003a000c00f00120004009800f01322e8c0188007181a306409a800514d2149c2a88539001630440fe86a90302308402080eb1839002e000800f01120592002c0011832001c606800f0112002c60d8013000a14e46c7801103fa0572009c00f01122e8c0b6801182ca3042002c00f17460044331400198320004608800518350036213800c800b003c002800981563052002c00900ae307c02a8c13001e198c0098d8b000a) (ReplayFast.packedGroup 6 0x27aa15ec3eb10910aee01c8a0910922b3447e42b9857208fc12288e0857323c4120897e856b29e44ed8969124208e44d742b38566283423d88fa856711dc23f88f885630924123886a855b090c12087f6847305dc11c429f81720372141c29f05050aae05083548547022c03642a182ee32fa14fc47708fe249a14dc7ed08f61e3a149c8a107e2200a147c3ed10010a261d88d5d00650a1e28188c685072a0423d892884ab095403d425191de09044bd40c181820944121824911b109c64958241136d09ae19e838284bb07a470b420d841a086a12ac11f0a5d08360f4820d0b6603ba129c399075a261a128c2470181092e1d68a00825f04bc1c583990fa908961128a5907561f7a112c3910b31018e2408062841302d410d419b833623da103c247152106f61a18aac835b06f40d68842840735840a2417381b605cc36b420182e60d5a0ebc51f1a3501ae0eb893903ae01ac4bc41d7932609344a341bd87ca0fc44f441ad87c621020cac44d154d062e0c5819505ce0b9461b419599be0bac61c401980321b1c17282eb1759062e61d8ceb05d233820bdc1770a6d05ce06d84cd15b5004e00981d682c7004c0de415980260b5a06bc01301ad00ce00980328273004c6e1410b802617ea075c0131a89034e0098d20812f004c04b402180260082050c0131a19024e311861a810f0734034c24704dd00ee26d85ac8073140c507401b86d201a200cc0a11751004e009801b044e034c385801b0d8a00e400d801900760f0410480130036145c1dc86e48077004c00d85170772116c01d86cf195100e64dc808700721a22043c01b0d8a1b8a01cc0e50036116c3a786ad007600e429640198032004c1c2801b044a0ffc39c80930a2e13fc26381f50e92021c344839f0726051406d871c8127006c11380128033004c00d8227070a0062048c42f0e6d00be25d84bf0c51006e35689b90d12024c085824b0e9200bc1c8835f003603ac09c83c50da600e40728c770122081a09cc0870d3d03ae075864d0a42190c2fc839108020cec6ab836f02c61a341fd86cc8127042c1af802f04961d240098093007600e434386e101ca1cec2068401179231e4633816d04f231ba085c75d005e006c12587490d121cc437184db0e36191432685ef0bfe148408583ff0e720ec4392873f075606b434e83fd0e32117c36181950eb5042e1d583dd1a86355c34e83fd07f61c64392873f06721a6417283d6805f004c11081730e8a1d7400982210c82272400d824b0e920e44064874f1aaa19142f786570e4a0d4c162401b803600bc1258087045e051200dc01300361c42071cbb5179a2e9c5f28be902162fba017c6890e4a092c3ae802f0e920f9c1d580130dc6038c20e862101922722071c013007600e41ff80e3031613b431c82730ce9038e0098039078a1cc411087aa805f092c3a483e70eba0eac26884db1a221bfc32286430c9a17bc6a5852108420c14379850703ce0564071802f0e7d038e0718139040500be33382a7005e0ce439586990622032c067817b08aa1d3a0bdc283086205ec1928ad882b3079c0ac82510401092e009851d0036144c21482c4840f00e41298bc6812309e400940198d12006c00980390022006409f851d0ca60372009c013012213f43ae8013012213f412e820704960e1406986fb09f2193c299826d04aa1c2a12ec25d00261ab404884fd070a034c37d845f0e1213e432785330b7e1ae212ec74f0eb61bec35681cd0026024427e875d046e1d5a048c689002602444dc825d03e6125c12a803917c209a650c8c4a84bb1a240098091007207cc24b825d04d203ec07c8c3e84d300e4352425d9372095635686fb038e073422f86be84a700ec01c8a6d18d906be24281ae8477036c0f6423789ae11dc242815c841f14141d3407580ea0122009c0130d1107fe3e68c76831700ec01c818b0c71004e107875d03fe004c37d823b01ca1cc20ffc087029207fc4dc4013810e05244dc801303ff0ed41624013810e094c0648149046e083c37d803b0072004c10a8173049613540ff83a507321c720ffc4f30c8a193c2f7853304d61dbc28486bd09ee0d2c3944013803607fc36886cd002613cc322864f0bde14cc1a583ed0d920104358849b0dbd094e0438149137200e40088d53076a1b8c37d820f012209743ae823b016603944d2423b94ce1bca11bc9b9010e00e40a481430776036c008422f81b60edc4c4420f8d8a083c4dc421f89c613fa107c09108c6021c0f086fb007600e4131875b0dc61ab40e6850a8417146425b420987820892103c03b007208a40f4821e83ff136426d86d083fb0904121880e83f327c421e84aa83ef121c18d84a883db0fec1ae41db87de03341a541d5853233220e9c2eb00560aa414085010105074649881c1838e278a0dec4ed06fe13242668668836313640d841a3839621b2092c281006e0c3c6e540e7860e129c19840c387d22012059caef17c501a60d285ed00d10206029858080cb100450040478492236a009c013008e1e741c58798808f0e341d2896080271e5c4a8839912b100160fa81eb1aa603b40408c4f187600a463a80af008e019466580ab000a329c0098d8319ae039c2b38d7901860342032cc4f187600a463a80651c5234f46538cd703fa04946498119002602bc2cd80b2824b011c04e40659876)) (q (ReplayFast.packedGroup 6 0x2c3c0d685ac80d30054021803f04a600541cc83ad0756010c01f804b09b613d432785331c0e140c1c284d115e2192405d833f08be01a41a5807708f616b405f83e50936294a05fc695004101de2818915102a245c1f2814a80d300541c284f102e5012e2818385134216ac481898b0e2605e41ee803b048e091440c4043802a0eac1d6839909b6140c1c2804307e6012c38989c68097136c27884d111d227044e7845f13aa13d4703804b10720f940ab40438a0623b4021847b07ba0fec05f85ac80970fec06d82008087274438989c2802b00544b880150fde012c021801506860cea025c01509e208a4021804b09b613cc32785330b7e1cd446f404b86ae136c279864f0a662224034824d0096035445d406990e2231444481cb0339012e0ba862c8087278400ac0150f3e0054065807709f2193c299804310fe012c0e380691055012e404808711a9010e03b84f90c9e14cc00a80cb09e208a402185bf002a032c03b836f162a19da021c4f90c8a0dbc281886708f6010c1b9804a81970054278822900ee13e4327853310fe0dec0ee85bf11aa073411b88d308aa032c4674077802a2502025c875040e1fe2021c87906ee1fe200ac4db09e6193c2998185002a010c3d9804b0eda091c34b877a8097136c279864f0a661de42df878e80870054021804b09b613cc327853300ee07340348361103d01de26d84f30c9e14cc24d88728097010c23b8015030a136c27986450b5e012c060883f005e0c02025c1dd09b613cc32685731c0e13c411484d1028e01dc0808465019e23941608045009623a2080c5030ffa21ac0ab83e5112101de1f984db09e6192c24683bb0e260b9c324814d08aa31dc19a81fb13a5010e0c284db09e6193c2998043007e0ac42df88e0808700540c2856909b613cc32685730a0620f4192837713b60cc444b84f10452010c4e2804506fe2754025c0e50201010e1f983bb0e260b9c177401589b613cc3278533002a010c025849b0f25012e00a87b2808700540c287f2802b061426d84f30c9e14cc3258531091a13c41148015009611dc0ee8077039a27c425584890346010c22a849b019623f2021c4650ea20a9c5ee8cc9198e010c09241a3849e09b203bc01509b613cc32285af10e61bd4446404b802a061411c401580960e040c284db09e6192c298848d0c8a13c411481dd064a278c44c89f100ee068c2328015019f07244e380cb808a2f7200ac35f0a0613c411484d10d66239c35a86b711ca035c0fb804504fe05d45f388eb037a0a9419c84f703ca173406780cb0c7a10cc00a41a3876a115466681c911dd01de278807708aa0f1c1c4407793a61be447780e501ae07241748c6a80970e0426d84f30c9e14cc325848d09e2012c0d98077039a27c4128826e80ef0e0402581850366077427882290516035c00f81a301a601dc1e5846509d22b8a03bc455059e01dc1638608834713c411483c50616068a0d9c185057206ca025c381030a136c279864b091a140c278822903ba0c941b8804b13e20e2c14580d701a6007c4ef84e908aa0e361e58ae284a308a4128845507960e0c486438b89e208a41e28389861633340e488e88097224c447886b11020904025437193960ae41b84383808a2fb21c0c4f1045208ba0d1c1a319990ac601f888a830b0dec1588381030a091c26d84f30c9e14cc33b85bf162506161238503007e19dc434847b00760f940c2438189b613cc32285af103e1bd441b42b186f6136c281883f07020304158877f0f5a11ec36e42b189b613cc326857306f6117c41f82b107020e0c23d85030182136c36e89cc870723944738045019a040a1c0c4f104520dec1b98146856313c411484db09e6051c41f86450ee221ac158847b06e600bc447437f875e2fb21bdc4f102750de60b68cc486ef0fac3db430b89e208a4185437382ea2be2017c0cd07de00bc548432588f611dc47842b587ca0f8c425414b88ee052a11cc9bd047224c20d9c50309b60ad4192804b08f60a6c0d988e086e3140c47882b508f6012a170c3ef05c107ee26d842f090a1a4c0fd844686df091c12288088367093406a40e7847e06ca052c0a501cd0bc634582f086db0cfc33d403f847e00fa01ec4b90079012e1f3804a81231374048404786da090c023436d9066090440940f193f20e6c078436586ca0924120883486cb237c121881a86970d2c1b2839906d71d94124877e817f02fc41d436591d2092441c4357848a08fc46f434b848a091c3b0839910290d16262844e8687091c11f8834868313a4227433b92e2278401f89ba86631ec44e5891110790c964e58957148e243c11c899a864728fc1f5884c86432b441ef83e510b50c6e1f285ac862f28d407287d0862706c42d6431189d20cf408d8630861f090443942ad855a1fec1248868829b0eec173814c861703cc0a64301949226744e686f512250bfe19f802085e3036c050898885df1ec40a689d485d3007c07842e781e227e41a086d685c30fb43b442db92be0e643cd425184a2091411f88dc85b329141d287ea85af259c1ce895285ab092447140b7816e07d210ecaff043a23ca149c29307d60fc44a540c38186228c1f588008527208c1f48826851f0a4c1f7828e859f230443d886f110e08e444a42c189d20cf41d7811b0d050afe15f88f508f223e215fc47b0902) (ReplayFast.packedGroup 6 0x1144277829e808f11741e3403b80721ef43b387810f82092401d40438e0e1bf437386bb0d222c04380401b831a006a01fc347113d001e021800713fa002c01f4043800e0e1402183c6807f280c42289f50f7a04744c7403d9c36357c0c34007807a088400384f1078e063c166803f040a181c1ee81b109e2063c27986450bde381c23e83c70a06002c268836703fa011c417898703b61e8201fc00709e20f1c00584f1031e13e432284d105660aea01ec00709e211941e3818f059a0244067809501ba1474102827d00e600fc6af80d509e20f1c0c780c9068e00f206ec095000e13c423283c7031e0b3404880cf1a6a03940788165093a05fc06e8d39003e2da457a40f181120512072c00709e211941e3818f059a02441014095800e13c423283c7031e0b340488e1b0baa081413a80ab03be171c01f80950ab62bd206ac01113521d0a01ec2ad051e035443e8875007a1fe206ac4db08fa140c1568aae819f03c40f4810080cb28140328a08800300940118000819b14bc13e40cb840609f205fc221079902ee1f981f306b602e6264860680f709cc03d40b7859608cc1548256812706240a6868517d501de03b83a9071e1f7203bc7e5072e295a004c2270a2e00241c28d5109fe03c427182af0016284c3518bf118f603e43e140098a2e089c05c8077001213fc27182af19ea003e3518a12801302e411385170126089c05b82af14261a8c5008517044e024c004822701e231ec0078cf706d233a205cc3bd017d01de113860b044e145c049822700ee02de2718175040627240f4834f032a084203bc517044e01dc049c5d504f901de1018009844e07a4273825b1cc60832003cae9000e002403b8a1108ee27dc3e08847019a27fc19b80d5132101de0038009078e01dc04982210fea293c0798a6308ee0cdc05b80e51a92233205bc829019a035449b4093800e00241e38529160632f2048c9c9163213ac05c4077800e00241e387f110c2297c52580cd032217dc2918091044201da048c7f10706232203bc9731192039402280fe8013114c00480bb044e0abc3518cf516e210a432a406981ca25ba004c4530176002411380b701e20abc0b4852902ea081403480910126214c03b88b48123032c07280911042202442e82a08197032c42e8c7a80d3140c06787df05c203f403440cf89a61d8c3ca80cf0ef903f619b84d30a0613840f387eb085e12140924009844e02dc078845301fa1f5451c80e5001103f6157874118f5032e0c880cd152d024e43b88250126252203bc04500ee2f440ad8a20812306442f9848d0122253443d8093808a01da034c7a300d21ea2004c953126a23440488093001102ee50980bb0fb622c40228227122e14a44d1817717b102ee43180b7149a1fcc0c880cd0bee148c07e810301ca011443e4007825a02ec110822702be05e4003817302ae1fd443280cb119905e609689ff108e27dc3e089450322033454c41578fca216445e81570322033402285f70a4603fa003c0070fa6290451b895911560c9c4fd41738fba295c42880cb1165057e09688c914221fc44308a5f149601140668a9b032102ee0af80bb142a057c05d83c3025a33bc1938a7e817704b41e185170175057e09683c30c16284a0abc7e501ca25aa0a6c66d0b3d052e04a8264824b0a6418c41019a5607d206ac3ef0a0e090c0af40cf863e0a44179407787de0c7c03b4043950e145c1138043017713fc27182af19ea182c3514043941e089c28b8043017627241a981750a2502ee113851700860b7c07880bb02ea035430a80ce81ab171423e40cf86ca003c0678b6d15ee2d9455483690fb2011445740438176089c02180d50fa228fc4fa88a9064e10843078557036e032400240d58176283c269804306ca033c23f891f10361e3446f81b91235033e496875914f5032e1938045019a19e430b81028177089c05d860b141d02fe113851709fe13143244069863e01a205dc227047a0ef405b80f101761f444aa89f5062e22a40228bbe81771fbc42f89bb023a29c205bc227139207a42738b19017605d426740778522033416185d7069901a61488299037500f61f7850308ee00f2025c04b07e20f8c40b404b90220f94480403d807a2aba021c32307ce0fbc42b403f8bbe02da01dc47b0f6d005601d87ef007600541d28a49007e00541d5803b004e29ea01fc0150732297401dc03b0f3e00ec00a83a512b600fc00a83ab075a0e6401d83850086012c03483f30e26251a034c5ab0a06209c149894b048e11e418885ad09ae259a025c3ad0732140c4128943048e25741f2845f05b611dc1894043927624e449e804187e61c4a01fc015074a0e044ad803b808200fc28180430faa1e4c122847b05f200ea021c7b3008300fc00a83a509b613d432285af060100fe26d8503002a0e14268803f070201a402584f50c8a381c02085ab00ee010c01d407788f611e43c1404189b613d43228e070096140c1c284d11aba010423d803b07ba0d541ae80bb067e010c33980208083136c27a86450096140c26887610f0e1e24576839107ca1e0c3c5803b008211dc14d4069870200fc26d85030efe1d941b5847b06361eba025c247048a1d82021c04315da0f943e240438ed6083c3b4403f89b6140c00a838509e20e641d683ab008600fc02583f300d216ac38982bf02e6)))) (q (q (ReplayFast.packedGroup 6 0x271c1fb8849113e251c5028a0b0042264a066c45f0016285400580cd08be000a066c17d0a3210b41fb83dd125a030406640198032050a066c4d108be114405f82bf0b4d032e001825e818b000c00a407b844601ea05fc4f509ae282a000c001009102ee15480f680f7000c1148453000608a403d80bb03e606a205dc07b000602140a140b98006051a03dc003045213f4001822908ba002c15781f30142003c001825f00f50286050835880f701ac5748cf8800f131403d4005855e103c0028006816b328c1868caa801300243aa409589ce07a404a8d5281670abc0b340a988fe26cc4b6404789d6011a04ac0950c6e082447b40958c3a0862048caeb158901ee266819a808f2a7c05a88f68087011c021899880c70724031405980b21fca03bc0ab03c101ce0398399072a1f0a039c24b0fbd00ee01d88d680cb019416a883680cb0904121881e80b30e64530401f88fe007a023c3ab0f49006e3db801b0b59010e1d287a680772a4c55089f08043041c073401f8392057200ec06d0152006200dc4d709b60b5a00cc54b0415004652687411491002636081770de1001e09e8cf6800b29fc53a840114c5000e008813f000a001c00880031216002400d89c90032143427681e908a6010c13a82168033143400c40098022002400880051392001c2768003121600cc00f8517003a04a445b401f936a1d341e5800b00b2017412c86ba800b004409f80048033049c0664005800e000c0088005099607d428784c30992049c12a82fd0031006e1e58064800b004400481830006001c069801f0a2e1394267800504fa00840a58046800b004400f85171a36000c55c807b03c6195409184110ab6006c039800500ee011401d407b803e060c00380d309ca07c426740738316229200fc1830022000c06b800701a608bc232801f09d20e32023c4c7099a0d2201ec0b318e10046001803d099607d40088007004e130c2648d2b081500f6008851d0006011c13e8007007a13b40f489c900e6086c31b8b0d053d01ce00381e9004e0402023c007007a13b4008851d04ea007201ec0110a3a000c00380210a2610a4212837c8023000c0ba8003000e004428b84e505be00f414f89c8807b004400185170baa032a008c0070022272427681e9053e0cf42674011800600f40fa81eb098e1334008838d000d00f60238465000e13a414f8011808e01cc232800303ea07ac003833d06b600f4076801080e707c40038047161a1192023c003000e146c03984e505be115c02381e90202043a023c047030634d4075407380e607640a24073800e01cc1e5804703d219ba03bc0e3000901ce0a280851a6a001c02389c902c634ac19e8650808f146c00180ca8043084c2c24003800604fc02380210006089c00380650796036c33f40659a9e1d3416640478042130c2648221000e006403d4021800601cc05f8227000e07bc0108464807f0cf4338400384f2000a00ccab3003e0b72001c00303e6089c110800700321324261850f04e600fc00f898505460bf201fc0ed15c6102c2dd4019800e02fc0f78003044e081401080cf08c9000e032814100de09cc0f980191afe05440b0822d022a08ac2948119000601e200cc065028201bc00381f30d0614740f780bf044e0884010860702d211942148b0700161f0c44f852911fa283c01f8077003203ec023407793ce0e944f6403f801600fc1948983196e05b464d406583de02fc113800701e234d403b83cb0e9a0b34010806480ef07cc0f780bf044e001c009850f161a019623284a10aed00fe01f89ee80430bec0de8020808f2a0c5888c548023131c1a0870504d5001e003813f000e011c1138011045e0f0a023c00700ee00460038011044e145c27f84c3098e07d409486548023001c11d818f008e00444e4846500ca1874275827704b901964e482cd0cb2001a008c007047604fc1c3801104f6001c11d813f070e0b3468d800b008e001c11d813f070e07cc0798091081e01946058c8501ea3172048c7b50f7e1f043dd877303321e0203bc13f079101ce1138070808f001c004c45d00e1001e00481f3017e089c00380bb01420f241ac403b812a1f8c18f87c6801300ec0048373000d00ee0038009007619241f980b8808718dc4c6827c8077001c00483bd07e602446d284650c0e10d411982cb0456074c12b40098012001c28d803b079201cc16685c5008e036403b80210016010a03bc00700760f2403982cd008e002428d851306a21714062828c8023103c005801080771174004c00900761192039c07301c100ee06a80770016038401d40d5879200260048006819f184c0a240c59a6a156a04ac31d064e1f22048c3b706b501de28b821e80e72aec03b4047876e0d6201fcbfd17620bac604403b881e004200dc18b13dd00460328cf2800f001c00885770122011c01f845d044203140f98529000e15dc005818f059a1894079803b00e61f0c06784250036025444f40cf9a6a03c4250403b8016063c16680070c4a0f741028d3501e2103401d810b00360254441889d0ffe047444d401b98122f845fe8bc717622f6c600801b1815025604a816d04d1025662280f518c902462288006807f001c023845d0a36004413e818f0016114431b803e808f011c0034011800e09e413a82ed019e0854023845d031e0b340ff879f0022) (q (ReplayFast.packedGroup 6 0x354c05c803f03d2011c038846480af071c4e34051992232d411a8cc4807f004c38680130006117402481dd169a00cc2298094806b000c4e34021942a004e00580b7039e002c049822300060f241e5803f028d002600c8464800f002453a800708c22812004c007140a002448e88b9000e28140e4845514d608dc53840079172001c53a801309f2193c29982a7000627642df891c800f0a9c001845d000d004e1c282a70fc20e8c1d683a9072e28f453a8a6514aa08f4341822309ca00d2003c91d13b20774539800708fe091445c81c704de16f40098147048a22e40e3800704de16f423f8021147a2b3c2698037925a0f3a010c0db006e07b2009cb4b16920f3c0a3822f159d001e45c81c7002622e4111896508a629ac0038a7080271f8428a88b9047a004c53584e308b613fc50280450041004e52a846103aa2812004c45f14e5001617880050ce61b0434d873d0e2e002457e40058026036417f80048027004c02b80a0800b014422f84550d4207cc002405989a616da02ac2410151014e1d28399114d01461d882c4809f08940278385025e08ec032404f80320144281804f00e6016423b85ad08aa2b9a028c7ef07322972027c12f070a08ec02783990eda0f941cc87e0809f214c1f28a548093227c50981c9153900de1d983bf00f500d619e811a80630fcc155400788ee001a017c461000500ae704802a805b0e94017402b92fa013a014c1d11195008627e8bdc803b117409d401988ba117c00c83f500e2007200cc01908521094010401988be000c22e802908a20062014c4510a32128c20b8e27096226340f18513023e360c73a82330596045403c822b046228b417582d302a6015404f8035065d006622f8071003100961bc8be2803b114400e82fc8047056c000400d82d20002003c485039a07e2000c619194e00040518bd080030004652800d194623fc71b85430056310c0038ad317a100361af800d0056023a006cc6319460004652802b1886001c5e88025001a186401188fe801b2f440068c6319460d7c1b48363195632a430c84270056310c0128001194a328c1428309000e329c05180490a72150c6c58541086e2944168832d090a2b2c656400d801a329a011c5d11c6e34cc2a1807501d100360008ca505ca3282000cca71946001c6508bd10b06150c21b85391b1614f40518031001a0004617802d010600a46318a171912014c0118133006d008e1818ca100be008c5348197012e0c54656848b033e02ec64e82e303c500a6016800d0052001c6508bd10b0614e42b2852b006d00a60158c43015a02bc044400d9942001c00685390b062f42006c35f01023282000c00d00c22f4404d8bd106be3284016802b1886001c6518619000214e46c585650b8201fc05a80e9019d00360158c43005200b450b8c63001a32ac0158c43015e32840038ca719460aa4181852b06d215bc71b85c0806f0034655402d8056310c6508ca7006e3224058802b188632a4003802c806f00ac01b8117013900de6538ca9194200ac62180071ada318c05785930aba362c2bf8ca28053322408c8ca71942064c2a485531b92001c0158c43005203440158c43015e02c46318c89142e019c651402d97a2160c29d8d79005900ae6518ca717a20c0c65080510056105c00380370b06393c2ba405180a2049c61740519942045c0038bd10b9e329a015cca10046329c0158bd0806f008c17182eb00de30ba015c145000e045c09385cf185d001e6538007154a00aa003cca3060600dc0158023164a045c09381210256310c64480b117a2186405180f501f6318c6548051029202646508281010a32ac0528c9f014e0a741af80f3000e02441ad83c4814f014c2e68dc91b1a29a4315810d032e32b41e9810b062a3292052c12b116d02660998cab010b0dd420740518056049c6218bd101f632a40958b25038500ae650802b056e2f42015cc2f05d600ac0288d83013101466c18c9f010a2f4401882eb013e014401180a5022e064c2a2854f086e0cb425181df032e154409a813118c635b464440a59b06327c0428bd100620bac04f8051004602942f385d5014e077c0cb80aa814f021404f8051164a029c65681ab0157154409a813118c61ddc64440a782b2037c2148020814b12942ba4099993e016c02e805f1912325c17b82350dd100ae5e88c2f193a02642e4802b185d026617585490bd615ac0d3818d01a632b2015c2eb0056328c1408296811f354c079408981de318a042c307060a32b40ac8caa8103362c0d28ca28047035c0118ca9194e328404082951945020604080850116022409c8c9d17a2186407089d68047008c04584270821019e1af81a48047019c65180890116329c655810b185e038c044808b021630bc0558c9d01c202240458ca7021630bc5e88023006202ac64e83050c3202642b585490a9e372429e843703420cb40e2808f0806069465040679956328c0538c2f17a202ac64e8067194e0c1430c809901020cac2f48ddf01aa15aa040c0e3194d019e65680dd00a200dc65383050c3202640cf80a50bd2179c6ef8551010204dc6448bd118c6008c05e806701c70bac65040e1831a0ccc64b40dd8156327206bc0a7185d03560c680d39d1a325a033c067022e044a067c37518c50336082800280431464216800b08be033422b8d510006) (ReplayFast.packedGroup 5 0x13c43c282410085004601f8455055e008432285ef09e2053c0088cf516e21c9c01983c4802b00fc00a80210c8a004c2688017003a00ac22f8acf125a030448283ce803b005c0098039002a11f40608aab004d005e00982f1159e24b400a80210c8a134410e83cf003a2412009c019002e2414024803f08aa34a4030813f002a004c01080350c8a1554026804f13c501260248016808311540624035925e24c411b892a802f001c00c80350042005c322892f121224c431182c90c3e00a44954035808200d200bc019009609044de804b048a00b401a80210c9616440e48171002e287c027c9e1046e00a44ef404b806a241c01382f10be900d6483800700ca0ad40138007056a0194483892d003200b401a84d10b5a136c4ba882b00c6253a01ac035009616b200fc485003d01265528d28808304fc00a402d808200b420b82f1050e00ac15680c310e6229424087b707561dea020c88d061e0a1c0168417159e22b4439839d16121eda01cc45f007d00de22a803e8063117c062402d805a22fc00a88990032232c0188029118500c6010864b0a6221cc0d788c6805b00b400c88be805b22fc018803f11961dec0208873115a11fc1d284f90c8a04fc4038249005900c601f803707761abc01840378ef6014c27c86450bde1dec45a88ad032204fc403403589b6235a005c00b058a0032015c02b07f20bf417a8b6901160bc4036402b86da3694222400f800a0022006c00d08a600da006ca0b006e1174509803511fa072c1228267001a10d401c82af001e227c05481dd16b9003621a8009113e251c0ad800900060f7401b800d00f600ac289863f09f62b3c5048d4f057900ae015806b0229011e1f18006807f000c0048014806f00240628a14805311540044027804219142688036804313e40278021004e00a2010c02109ea135c16c84f8805313d426b84f9004229dc1d587ea8043115402840138052391447981cd10e500260098051140200fc0018021009e1364111890d00120f24166804700720acc28f86150b59002600980511402008426c803f0446000c00484eb0032284c02482b302ba120c02d844e804300fc111802080a3014422880130006077402481610e1a00ca028c003007e088c2328009008f01c40a3403f808e004c0aa803f113e000c0288a15017e192c2c8816f00ae23f202dc15500b6227a028c047002601445008155007e227c001805b88a201240b78a150a4a13644d540518026017c44f800300b6017404686e70dee1aec1d081c700a1011e00181e9008e13b410b808d00bf05d4019404783d200fc023800909d6085c0018261037e05d41a2865a808f))) (q (q (ReplayFast.packedGroup 4 0x7c00b801d0062012c01b82070b7a021c01940178096011c00b801f005600c40138037047e016429986970065005e0278047002e012c00d8029008200ec157803f03ba2d7c02682c70c6901360c081d6808f013c0164017804e00c40288016806b011c026803480a3013c01f801502f6006a027c019002a00dc0188acf0096007c01984d307a901361f080068097006c23d801480930014001404588c20022006c2b7001900e6022800c800b11840024011801200e2007c011001d00160088004808700443fa404180222a1201fc011036900ee008813c8073004403e4037802229ba01ac011143900ce00888cc806300444f2402d80222a2a015c0111461009e00889be8043004453f401f8022293a00ec01110c9006e0088a88802f00444bb4015802224ca009c1c7127d004601b801105e2005c0088013064200fc00a84d715ce1d4c1444015802200fc0158014802f00441788011018a00ac0208ac700262aac00ac45f125a11f403285ac802300dc0088013159e24b400a80310506005a00ac011002600b45638031003624bc00a8930803724b45638acf003626ec12089050b59006e5638acf08f6005400d82411379005e138801a802b007c01d4011802600e40108645159e00542688221139203244968905079e005c0088006802f) (ReplayFast.packedGroup 3 0x2f72004c00308c2000c007800900222b0c3c8803908ba114c0ee8b1502d22c5c5ee80230392004a007c00f002300bc001400f8012097c007800d97c633440068cd6801f11840014009800614546a883c10011001e0fa80c7007900160e481c08007000c00c80170029000e0018005001e001c01f81dd04520044084401785e2000a008c007002100560a380078092000e001801f09a600cc00a801b003a001a001c0170006001c25184550075007601b8055004d006e00b800709462b3c00d8034800f007c016800700320082003c02d000e04ec00e40078086009c0dc80068037000c1028455007602ca00bc04f005a)) (q (ReplayFast.packedGroup 2 0x440b58001001a000c23180cd000a01dc01240138022003c46140118006116c006400f801e003606580050019003e007800308c610d4157400f801210d40b58001000a1c0c001802f04c50026008800902210016001802f000a0114001400580061e44561800508c200e2002c00308ba2b0c0ee8b15000a) (ReplayFast.packedGroup 1 0x800b09fa000a000c003008a002413280010022003c00287eb000e00344fc8c70801b0044007800100d2296a000c0130012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25061 : (runProg 6 (evenMask 217) (s25061,get4 s25061 0) p25061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h63 h64 h68 h76 h79 h80 h82 h84 h90 h93 h94 h99 h104 h109 h114 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u81 := (R u114 (R u90 (R u82 Z899 82) 90) 114)
  have u86 := (R u114 (R u90 (R u82 Z908 82) 90) 114)
  have u66 := (R u114 (R u90 (R u82 Z910 82) 90) 114)
  have u26 := (R u90 Z1288 90)
  have u50 := (R u114 Z2560 114)
  have u113 := (R u116 (R u114 (R u82 Z2590 82) 114) 116)
  have u118 := (R u116 (R u114 (R u82 Z2599 82) 114) 116)
  have u98 := (R u116 (R u114 (R u82 Z2602 82) 114) 116)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s25061 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4910 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1363 u28 28),(R (R Z5679 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,(R (R Z6865 u68 68) u99 99),Z2402,Z2402⟩,Z3737⟩,⟨⟨(R u7 Z316 7),(R (R Z5102 u84 84) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u1 Z1663 1),(R Z5863 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2792 62),(R (R Z7273 u99 99) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5260 u86 86) u109 109),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u7 Z1981 7),(R Z6216 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3124,(R (R Z7823 u99 99) u104 104),Z3124,Z3124⟩,(R Z4484 u109 109)⟩,⟨⟨Z1049,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1049,Z1049⟩,⟨(R Z2240 u99 99),(R (R Z6604 u98 98) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3449,(R (R Z4772 u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4952 u93 93),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u90 Z1421 90),Z5720,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6896 u104 104),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3801⟩,⟨⟨(R u7 Z340 7),(R Z5138 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1789,(R Z5968 u68 68),Z1789,Z1789⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7589 u28 28) u98 98),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4132 u84 84)⟩,⟨⟨(R u80 Z680 80),(R Z5295 u86 86),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z2043,Z6404,Z2043,Z2043⟩,Z3317,Z4564⟩,⟨⟨(R u7 Z1141 7),(R Z5552 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2256,Z6708,Z2256,Z2256⟩,Z3546,(R (R Z4814 u76 76) u93 93)⟩⟩,⟨⟨⟨Z156,Z4991,Z156,Z156⟩,⟨(R u62 Z1509 62),Z5772,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2632,(R Z7043 u28 28),Z2632,Z2632⟩,Z3854⟩,⟨⟨(R u65 Z428 65),(R (R Z5183 u84 84) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1843 u52 52),Z6032,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2948 57),Z7654,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4248 u86 86)⟩,⟨⟨(R u80 Z804 80),(R (R Z5442 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u121 Z2119 121),Z6472,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨Z1182,Z5589,Z1182,Z1182⟩,⟨Z2285,(R (R Z6756 u68 68) u98 98),Z2285,Z2285⟩,Z3619,(R Z4847 u76 76)⟩⟩,⟨⟨⟨Z247,Z5054,Z247,Z247⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5815 u63 63) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R u114 Z2706 114) 116),(R Z7178 u28 28),(R u116 (R u114 Z2706 114) 116),(R u116 (R u114 Z2706 114) 116)⟩,Z3879⟩,⟨⟨Z497,(R (R Z5232 u86 86) u93 93),Z497,Z497⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6132 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3034 57),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4362⟩,⟨⟨Z942,Z5479,Z942,Z942⟩,⟨Z2196,(R Z6536 u28 28),Z2196,Z2196⟩,Z3415,(R (R Z4734 u76 76) u86 86)⟩,⟨⟨(R Z1233 u84 84),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u62 Z2354 62),(R Z6835 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3671,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4922 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1370,(R (R Z5692 u63 63) u127 127),Z1370,Z1370⟩,⟨(R Z2425 u63 63),(R (R Z6874 u68 68) u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3756⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1675 1),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2829,(R Z7322 u28 28),Z2829,Z2829⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨Z615,(R (R (R Z5267 u63 63) u86 86) u127 127),Z615,Z615⟩,⟨(R u7 Z1990 7),Z6245,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3193 62),Z4506⟩,⟨⟨(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R Z5524 u93 93) u109 109),(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R (R Z1075 u81 81) u93 93) u117 117)⟩,⟨Z2244,(R Z6628 u98 98),Z2244,Z2244⟩,Z3503,(R (R (R Z4776 u76 76) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4964,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5734 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u80 Z2493 80),Z6920,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3818⟩,⟨⟨(R u71 Z363 71),(R (R Z5153 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1819,(R (R Z5989 u28 28) u68 68),Z1819,Z1819⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7593 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u80 Z691 80),(R Z5304 u86 86),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z2051,(R Z6420 u98 98),Z2051,Z2051⟩,Z3321,(R Z4590 u109 109)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5563 u93 93) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2260,(R (R Z6723 u68 68) u98 98),Z2260,Z2260⟩,Z3574,(R (R Z4821 u76 76) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z5001 u63 63) u127 127),Z163,Z163⟩,⟨(R u62 Z1520 62),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2637 u52 52),(R Z7108 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3861⟩,⟨⟨Z440,(R Z5190 u84 84),Z440,Z440⟩,⟨Z1879,(R Z6064 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2959 121),(R (R Z7690 u28 28) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4326⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z5455,(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z2157,(R Z6493 u28 28),Z2157,Z2157⟩,Z3375,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z1195,(R (R Z5607 u63 63) u127 127),Z1195,Z1195⟩,⟨(R Z2293 u76 76),(R Z6761 u68 68),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3635,(R Z4856 u76 76)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5059 u84 84) u86 86) u93 93),Z270,Z270⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5829 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2729,Z7232,Z2729,Z2729⟩,(R Z3976 u76 76)⟩,⟨⟨Z515,(R Z5238 u86 86),Z515,Z515⟩,⟨Z1931,(R Z6152 u104 104),Z1931,Z1931⟩,⟨(R u121 Z3058 121),(R (R Z7753 u28 28) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4380 u93 93)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5491,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2207,(R Z6548 u28 28),Z2207,Z2207⟩,Z3425,(R Z4740 u76 76)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z5655 u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2362 62),(R (R Z6842 u28 28) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3690,(R Z4896 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4926 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1378,Z5705,Z1378,Z1378⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6888,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3761⟩,⟨⟨(R u71 Z328 71),(R (R Z5119 u84 84) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1723,Z5906,Z1723,Z1723⟩,⟨(R Z2850 u63 63),(R Z7343 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4076⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5275 u86 86),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u7 Z1997 7),Z6260,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3202 126),(R Z4524 u109 109)⟩,⟨⟨Z1086,(R Z5530 u93 93),Z1086,Z1086⟩,⟨Z2248,(R Z6644 u99 99),Z2248,Z2248⟩,Z3512,(R (R Z4782 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4968 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1458,(R (R Z5752 u63 63) u127 127),Z1458,Z1458⟩,⟨(R u57 Z2522 57),Z6971,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3825⟩,⟨⟨(R u1 Z392 1),(R Z5162 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1825,(R (R Z6004 u68 68) u99 99),Z1825,Z1825⟩,⟨(R u116 Z2911 116),Z7619,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4194 u86 86)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5311 u63 63) u86 86) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2055,Z6436,Z2055,Z2055⟩,Z3335,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u71 Z1163 71),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2270,(R Z6727 u68 68),Z2270,Z2270⟩,Z3596,(R Z4835 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5027,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1564,(R (R Z5792 u109 109) u117 117),Z1564,Z1564⟩,⟨(R u116 (R u114 Z2693 114) 116),(R Z7133 u28 28),(R u116 (R u114 Z2693 114) 116),(R u116 (R u114 Z2693 114) 116)⟩,Z3866⟩,⟨⟨(R Z461 u26 26),(R Z5212 u86 86),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1894,(R Z6084 u104 104),Z1894,Z1894⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7733 u28 28) u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4334⟩,⟨⟨(R u1 Z828 1),Z5464,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2169,(R Z6504 u98 98),Z2169,Z2169⟩,Z3382,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z1205,Z5618,Z1205,Z1205⟩,⟨Z2308,(R (R Z6808 u28 28) u68 68),Z2308,Z2308⟩,Z3647,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R Z5069 u84 84) u86 86) u117 117),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1637,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1637,Z1637⟩,⟨Z2740,(R Z7248 u28 28),Z2740,Z2740⟩,(R Z4002 u76 76)⟩,⟨⟨(R Z543 u76 76),(R Z5244 u86 86),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1949,Z6184,Z1949,Z1949⟩,⟨Z3071,(R (R Z7760 u28 28) u104 104),Z3071,Z3071⟩,(R Z4416 u93 93)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2213,(R Z6568 u28 28),Z2213,Z2213⟩,Z3434,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),Z5663,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u62 Z2368 62),(R (R Z6847 u28 28) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3710,(R Z4901 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4930 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1390,Z5710,Z1390,Z1390⟩,⟨Z2456,Z6892,Z2456,Z2456⟩,Z3784⟩,⟨⟨Z334,(R (R (R Z5126 u63 63) u84 84) u127 127),Z334,Z334⟩,⟨Z1773,Z5942,Z1773,Z1773⟩,⟨(R (R Z2873 u117 117) u127 127),Z7572,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4108 u117 117)⟩,⟨⟨Z657,(R (R (R Z5284 u63 63) u86 86) u127 127),Z657,Z657⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6276 u104 104),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u126 Z3304 126),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z5544 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2252,Z6672,Z2252,Z2252⟩,Z3524,(R Z4804 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4982,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1469,(R (R Z5760 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2626,(R Z6995 u28 28),Z2626,Z2626⟩,Z3830⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1833,(R Z6020 u68 68),Z1833,Z1833⟩,⟨(R u57 Z2933 57),(R Z7646 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4206 u86 86)⟩,⟨⟨(R u7 Z725 7),Z5431,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u57 Z2089 57),(R Z6456 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351,(R Z4640 u109 109)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5581 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2276,(R (R Z6741 u68 68) u99 99),Z2276,Z2276⟩,Z3613,(R Z4840 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5040,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1579 u63 63),(R (R Z5801 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 Z2698 116),(R (R Z7153 u99 99) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3875⟩,⟨⟨(R u90 Z476 90),(R (R Z5222 u86 86) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6108,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u57 Z3021 57),(R Z7737 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4344⟩,⟨⟨Z922,Z5471,Z922,Z922⟩,⟨(R (R Z2186 u98 98) u122 122),Z6520,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3388,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨Z1228,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1228,Z1228⟩,⟨Z2318,(R (R Z6819 u28 28) u68 68),Z2318,Z2318⟩,Z3654,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5095 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u80 Z1649 80),(R Z5847 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 Z2780 62),(R Z7254 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4014 u76 76)⟩,⟨⟨Z555,(R (R Z5254 u86 86) u117 117),Z555,Z555⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6196 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7793,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4452⟩,⟨⟨Z1038,(R Z5509 u93 93),Z1038,Z1038⟩,⟨Z2234,(R Z6584 u104 104),Z2234,Z2234⟩,Z3443,(R (R Z4765 u76 76) u84 84)⟩,⟨⟨Z1352,(R (R Z5671 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u126 Z2391 126),(R (R Z6857 u68 68) u98 98),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3716,(R Z4906 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4911 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1364 u28 28),(R (R Z5683 u109 109) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2408,(R (R Z6866 u68 68) u99 99),Z2408,Z2408⟩,Z3738⟩,⟨⟨(R u7 Z317 7),(R (R Z5103 u84 84) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1669 1),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2825,(R Z7284 u104 104),Z2825,Z2825⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5261 u86 86),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u7 Z1984 7),Z6224,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7824 u99 99) u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4486⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z5521 u93 93),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨(R Z2241 u99 99),(R (R Z6612 u98 98) u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3454,(R (R Z4773 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4955,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1424 90),(R (R Z5724 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2481,Z6897,Z2481,Z2481⟩,Z3803⟩,⟨⟨(R u7 Z341 7),(R Z5141 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1790,(R Z5980 u68 68),Z1790,Z1790⟩,⟨Z2878,(R (R Z7590 u28 28) u99 99),Z2878,Z2878⟩,(R Z4142 u84 84)⟩,⟨⟨(R u80 Z682 80),(R Z5296 u86 86),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z2044,Z6408,Z2044,Z2044⟩,Z3318,(R Z4576 u117 117)⟩,⟨⟨(R u7 Z1143 7),(R Z5556 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2257,(R Z6713 u68 68),Z2257,Z2257⟩,Z3550,(R (R Z4815 u76 76) u93 93)⟩⟩,⟨⟨⟨Z158,(R Z4994 u109 109),Z158,Z158⟩,⟨(R u62 Z1510 62),(R (R Z5773 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2633,(R Z7097 u28 28),Z2633,Z2633⟩,Z3858⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1844 u52 52),Z6052,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2954 121),(R (R Z7662 u98 98) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4250 u63 63) u86 86) u127 127)⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),Z5445,(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R u121 Z2123 121),(R Z6476 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359,Z4654⟩,⟨⟨Z1183,Z5591,Z1183,Z1183⟩,⟨(R Z2290 u76 76),(R (R Z6757 u68 68) u99 99),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3620,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5055 u63 63) u127 127),Z267,Z267⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5816 u63 63) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2709 116),(R Z7217 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3881⟩,⟨⟨Z499,(R (R (R (R Z5234 u63 63) u86 86) u93 93) u127 127),Z499,Z499⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨(R u121 Z3046 121),(R (R Z7744 u28 28) u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z943,(R (R Z5480 u63 63) u127 127),Z943,Z943⟩,⟨Z2198,(R (R Z6540 u28 28) u98 98),Z2198,Z2198⟩,Z3417,(R Z4736 u76 76)⟩,⟨⟨(R (R Z1234 u84 84) u86 86),(R (R Z5651 u63 63) u127 127),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R u62 Z2356 62),(R (R Z6839 u28 28) u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3674,(R Z4886 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4923 u86 86) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1372,(R (R Z5701 u63 63) u127 127),Z1372,Z1372⟩,⟨(R Z2427 u63 63),(R Z6878 u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3758⟩,⟨⟨(R u71 Z322 71),(R (R Z5112 u84 84) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1703 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2832,Z7332,Z2832,Z2832⟩,(R Z4052 u84 84)⟩,⟨⟨Z620,(R Z5270 u86 86),Z620,Z620⟩,⟨(R u7 Z1993 7),Z6248,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u62 Z3194 62) u64 64),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z1078,(R Z5525 u93 93),Z1078,Z1078⟩,⟨Z2245,(R Z6632 u99 99),Z2245,Z2245⟩,Z3505,(R (R Z4777 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4965 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1449,(R (R Z5737 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u80 Z2499 80),(R Z6922 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3821⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5155 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1820,(R (R Z5992 u28 28) u68 68),Z1820,Z1820⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7594 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4178 u84 84)⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5306 u63 63) u86 86) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z2052,(R Z6424 u99 99),Z2052,Z2052⟩,Z3322,Z4594⟩,⟨⟨(R u7 Z1149 7),(R (R Z5564 u93 93) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2261,(R (R Z6724 u68 68) u99 99),Z2261,Z2261⟩,Z3579,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z5011 u63 63) u127 127),Z164,Z164⟩,⟨Z1553,Z5786,Z1553,Z1553⟩,⟨(R u116 Z2644 116),Z7124,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3862⟩,⟨⟨Z444,(R (R (R Z5191 u63 63) u84 84) u127 127),Z444,Z444⟩,⟨Z1883,Z6068,Z1883,Z1883⟩,⟨(R u121 Z2960 121),(R (R Z7692 u28 28) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4328⟩,⟨⟨(R u1 Z823 1),Z5457,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2159,(R Z6495 u28 28),Z2159,Z2159⟩,Z3376,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z1197,Z5614,Z1197,Z1197⟩,⟨(R Z2294 u76 76),(R Z6767 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3642,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z271,(R (R Z5060 u84 84) u86 86),Z271,Z271⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2732,(R Z7238 u28 28),Z2732,Z2732⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z519,(R (R Z5239 u86 86) u109 109),Z519,Z519⟩,⟨Z1937,Z6160,Z1937,Z1937⟩,⟨(R u121 Z3059 121),(R (R Z7754 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4390 u93 93) u109 109)⟩,⟨⟨(R Z968 u84 84),Z5492,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2209,(R (R Z6552 u28 28) u104 104),Z2209,Z2209⟩,Z3427,(R (R Z4743 u76 76) u109 109)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z5659 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2364 62),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3691,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4927 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1384,(R (R Z5706 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R Z2452 u79 79) u127 127),Z6889,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3762⟩,⟨⟨(R u71 Z329 71),(R Z5120 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1725,Z5910,Z1725,Z1725⟩,⟨(R Z2851 u63 63),(R (R Z7357 u28 28) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4080⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5276 u63 63) u86 86) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u71 Z2018 71),(R Z6264 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),Z4528⟩,⟨⟨(R Z1098 u18 18),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2249,(R Z6652 u99 99),Z2249,Z2249⟩,Z3515,(R (R (R (R Z4783 u63 63) u76 76) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4969 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1459,Z5754,Z1459,Z1459⟩,⟨(R u57 Z2525 57),(R Z6972 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3826⟩,⟨⟨(R u1 Z398 1),(R Z5163 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1827,(R Z6008 u68 68),Z1827,Z1827⟩,⟨Z2913,Z7627,Z2913,Z2913⟩,(R Z4201 u86 86)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5312 u63 63) u86 86) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2056,Z6440,Z2056,Z2056⟩,Z3337,(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u71 Z1165 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2271,(R Z6737 u68 68),Z2271,Z2271⟩,Z3608,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5028 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1574,(R Z5793 u109 109),Z1574,Z1574⟩,⟨(R u116 (R u114 Z2694 114) 116),(R (R Z7145 u98 98) u99 99),(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩,Z3868⟩,⟨⟨Z462,(R Z5217 u86 86),Z462,Z462⟩,⟨Z1895,Z6092,Z1895,Z1895⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7734 u28 28) u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4338 u109 109)⟩,⟨⟨(R u1 Z830 1),Z5468,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2175,(R Z6508 u99 99),Z2175,Z2175⟩,Z3384,(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z1206,Z5620,Z1206,Z1206⟩,⟨Z2310,(R (R Z6811 u68 68) u99 99),Z2310,Z2310⟩,Z3649,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R u80 Z1638 80),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2741,(R Z7251 u28 28),Z2741,Z2741⟩,(R Z4008 u76 76)⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R (R Z5246 u63 63) u86 86) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1950,Z6188,Z1950,Z1950⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7763 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨Z1023,Z5506,Z1023,Z1023⟩,⟨Z2219,(R Z6572 u98 98),Z2219,Z2219⟩,Z3437,(R (R Z4756 u76 76) u84 84)⟩,⟨⟨(R u90 (R u82 Z1328 82) 90),Z5665,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u126 Z2386 126),(R (R Z6849 u68 68) u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3712,(R (R (R Z4902 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4933 u86 86) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1391,(R Z5713 u117 117),Z1391,Z1391⟩,⟨(R Z2475 u64 64),(R Z6893 u98 98),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3786⟩,⟨⟨(R u7 Z335 7),(R Z5128 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1779,(R Z5956 u68 68),Z1779,Z1779⟩,⟨(R Z2874 u117 117),Z7574,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4116⟩,⟨⟨Z660,(R (R (R Z5288 u86 86) u109 109) u117 117),Z660,Z660⟩,⟨Z2036,Z6280,Z2036,Z2036⟩,(R u126 Z3305 126),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z5548 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2253,(R Z6676 u104 104),Z2253,Z2253⟩,Z3528,(R Z4810 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1470,(R Z5761 u109 109),Z1470,Z1470⟩,⟨Z2629,(R (R Z6996 u28 28) u104 104),Z2629,Z2629⟩,Z3833⟩,⟨⟨(R u65 Z422 65),(R (R Z5174 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1836,(R Z6028 u68 68),Z1836,Z1836⟩,⟨(R u57 Z2938 57),(R (R Z7647 u28 28) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4208 u86 86)⟩,⟨⟨(R u80 Z798 80),Z5434,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u57 Z2095 57),Z6460,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3352,(R Z4642 u109 109)⟩,⟨⟨(R u71 Z1172 71),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2279,(R (R Z6743 u68 68) u104 104),Z2279,Z2279⟩,Z3614,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5041 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1584,(R (R Z5810 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u116 Z2700 116),(R Z7158 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3876⟩,⟨⟨(R u90 Z485 90),(R (R Z5225 u86 86) u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1920 u117 117),Z6120,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3022 57),(R Z7740 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4350⟩,⟨⟨Z926,(R (R Z5472 u63 63) u127 127),Z926,Z926⟩,⟨(R (R Z2187 u98 98) u122 122),Z6524,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3390,(R (R Z4726 u63 63) u127 127)⟩,⟨⟨(R (R Z1229 u84 84) u86 86),Z5635,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2320,(R Z6825 u68 68),Z2320,Z2320⟩,Z3661,(R Z4873 u76 76)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z5097 u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u80 Z1651 80),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u62 Z2781 62),(R Z7256 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4022 u76 76)⟩,⟨⟨Z561,(R Z5255 u86 86),Z561,Z561⟩,⟨(R (R Z1975 u98 98) u118 118),Z6200,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z3116,(R (R (R Z7798 u98 98) u99 99) u104 104),Z3116,Z3116⟩,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z1044,(R Z5516 u93 93),Z1044,Z1044⟩,⟨(R Z2236 u99 99),Z6588,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3445,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩,⟨⟨Z1355,Z5673,Z1355,Z1355⟩,⟨(R u126 Z2393 126),(R (R (R Z6858 u68 68) u98 98) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3719,(R (R Z4907 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4914 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5686 u63 63) u109 109) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2412,(R (R Z6869 u68 68) u104 104),Z2412,Z2412⟩,Z3739⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1672 1),(R (R Z5868 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2826,Z7287,Z2826,Z2826⟩,(R Z4038 u76 76)⟩,⟨⟨Z599,(R (R Z5264 u86 86) u117 117),Z599,Z599⟩,⟨(R u7 Z1986 7),Z6232,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7827 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4494⟩,⟨⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z5522 u93 93),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨Z2242,(R Z6616 u98 98),Z2242,Z2242⟩,Z3498,(R (R Z4774 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4957,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1427,(R Z5725 u109 109),Z1427,Z1427⟩,⟨(R u80 Z2484 80),Z6898,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3805⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1791,(R Z5984 u68 68),Z1791,Z1791⟩,⟨Z2881,(R Z7591 u28 28),Z2881,Z2881⟩,(R Z4154 u84 84)⟩,⟨⟨Z683,(R (R (R Z5297 u63 63) u86 86) u127 127),Z683,Z683⟩,⟨Z2045,(R Z6412 u28 28),Z2045,Z2045⟩,Z3319,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2258,(R Z6719 u68 68),Z2258,Z2258⟩,Z3551,(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨Z161,(R Z4998 u117 117),Z161,Z161⟩,⟨(R u62 Z1515 62),(R (R Z5782 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2634 u52 52),Z7103,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩,⟨⟨(R u65 Z431 65),(R (R Z5187 u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u99 99) u104 104),Z6056,(R (R (R (R Z1866 u68 68) u98 98) u99 99) u104 104),(R (R (R (R Z1866 u68 68) u98 98) u99 99) u104 104)⟩,⟨(R u121 Z2956 121),(R Z7688 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4252 u63 63) u86 86) u127 127)⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z5452,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R u121 Z2125 121),Z6484,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372,(R Z4660 u117 117)⟩,⟨⟨Z1189,Z5595,Z1189,Z1189⟩,⟨(R Z2291 u76 76),(R (R Z6759 u68 68) u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3632,(R (R Z4851 u76 76) u109 109)⟩⟩,⟨⟨⟨Z268,(R (R Z5056 u63 63) u127 127),Z268,Z268⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z7223,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,(R Z3903 u84 84)⟩,⟨⟨Z503,(R Z5235 u86 86),Z503,Z503⟩,⟨Z1925,(R Z6144 u99 99),Z1925,Z1925⟩,⟨(R u121 Z3047 121),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2200,(R (R Z6541 u28 28) u99 99),Z2200,Z2200⟩,Z3422,(R Z4738 u76 76)⟩,⟨⟨Z1235,(R (R Z5652 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u62 Z2358 62),(R (R (R Z6840 u28 28) u68 68) u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3675,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4924 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1373,(R Z5702 u117 117),Z1373,Z1373⟩,⟨(R (R Z2449 u79 79) u109 109),Z6884,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3759⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1706 u98 98) u99 99) u113 113),Z5890,(R (R (R Z1706 u98 98) u99 99) u113 113),(R (R (R Z1706 u98 98) u99 99) u113 113)⟩,⟨Z2837,(R Z7333 u28 28),Z2837,Z2837⟩,Z4062⟩,⟨⟨Z621,(R (R Z5273 u86 86) u117 117),Z621,Z621⟩,⟨(R u7 Z1995 7),Z6252,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3195 126),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z1079,(R Z5527 u93 93),Z1079,Z1079⟩,⟨Z2246,(R (R Z6636 u99 99) u104 104),Z2246,Z2246⟩,Z3506,(R (R (R Z4780 u76 76) u86 86) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4966 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1450,(R Z5747 u117 117),Z1450,Z1450⟩,⟨(R Z2501 u104 104),Z6959,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3823⟩,⟨⟨Z387,(R (R (R Z5156 u63 63) u84 84) u127 127),Z387,Z387⟩,⟨Z1822,(R Z5996 u68 68),Z1822,Z1822⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7596 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z703 u94 94),(R (R Z5307 u86 86) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2053,Z6428,Z2053,Z2053⟩,Z3326,Z4602⟩,⟨⟨(R u71 Z1158 71),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2262,(R Z6725 u68 68),Z2262,Z2262⟩,Z3589,(R Z4828 u76 76)⟩⟩,⟨⟨⟨Z166,(R Z5017 u117 117),Z166,Z166⟩,⟨Z1554,(R (R Z5787 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u116 Z2646 116),(R Z7128 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3863⟩,⟨⟨Z453,(R (R (R Z5192 u63 63) u84 84) u127 127),Z453,Z453⟩,⟨Z1888,(R Z6076 u99 99),Z1888,Z1888⟩,⟨(R u121 Z2963 121),(R Z7693 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4330⟩,⟨⟨(R u1 Z825 1),Z5459,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2162,(R Z6496 u28 28),Z2162,Z2162⟩,Z3378,Z4698⟩,⟨⟨Z1200,(R (R Z5616 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2299,(R (R Z6769 u28 28) u68 68),Z2299,Z2299⟩,Z3644,(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z5064 u84 84) u86 86),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5832 u109 109) u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2735,Z7244,Z2735,Z2735⟩,(R Z3990 u76 76)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5240 u86 86),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1945,Z6168,Z1945,Z1945⟩,⟨(R u121 Z3060 121),(R Z7755 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4402 u93 93)⟩,⟨⟨Z976,(R (R Z5493 u63 63) u127 127),Z976,Z976⟩,⟨Z2210,(R Z6557 u28 28),Z2210,Z2210⟩,Z3428,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u121 Z1277 121),Z5661,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2365 62),(R (R Z6844 u28 28) u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3696,(R (R Z4898 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4928 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1388,(R (R Z5707 u63 63) u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6890,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3763⟩,⟨⟨(R u71 Z332 71),(R Z5122 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1734,Z5918,Z1734,Z1734⟩,⟨Z2857,(R Z7358 u28 28),Z2857,Z2857⟩,Z4088⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z5277 u86 86) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u71 Z2019 71),(R Z6268 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3302 126),(R Z4540 u117 117)⟩,⟨⟨(R Z1102 u18 18),(R (R Z5534 u93 93) u109 109),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2250,(R Z6656 u104 104),Z2250,Z2250⟩,Z3519,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4975 u93 93) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1461,(R Z5757 u117 117),Z1461,Z1461⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,Z3827⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1829,(R (R Z6012 u68 68) u104 104),Z1829,Z1829⟩,⟨(R u116 Z2922 116),(R Z7633 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩,(R Z4203 u86 86)⟩,⟨⟨(R u7 Z722 7),(R Z5421 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,Z3339,(R Z4624 u109 109)⟩,⟨⟨(R u71 Z1167 71),(R Z5578 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2273,(R (R Z6738 u28 28) u68 68),Z2273,Z2273⟩,Z3610,(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1577 u63 63),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u116 (R u114 Z2695 114) 116),(R Z7146 u98 98),(R u116 (R u114 Z2695 114) 116),(R u116 (R u114 Z2695 114) 116)⟩,Z3873⟩,⟨⟨(R Z464 u26 26),(R Z5219 u86 86),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1897,Z6100,Z1897,Z1897⟩,⟨Z3018,(R Z7735 u28 28),Z3018,Z3018⟩,(R Z4340 u109 109)⟩,⟨⟨Z917,(R Z5469 u117 117),Z917,Z917⟩,⟨(R (R Z2183 u98 98) u122 122),Z6512,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3385,(R Z4716 u117 117)⟩,⟨⟨Z1207,Z5622,Z1207,Z1207⟩,⟨Z2313,(R Z6815 u68 68),Z2313,Z2313⟩,Z3651,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5092 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u80 Z1640 80),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2744,(R (R Z7252 u28 28) u104 104),Z2744,Z2744⟩,(R Z4010 u76 76)⟩,⟨⟨Z548,(R Z5247 u86 86),Z548,Z548⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z6192,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7765 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨Z1027,(R (R Z5507 u63 63) u127 127),Z1027,Z1027⟩,⟨Z2222,(R Z6576 u99 99),Z2222,Z2222⟩,Z3439,(R (R (R Z4760 u76 76) u84 84) u109 109)⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5668 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2388 126),(R Z6853 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3713,(R (R (R Z4903 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4934 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1392,Z5715,Z1392,Z1392⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6894 u99 99),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3787⟩,⟨⟨(R u7 Z337 7),(R (R Z5130 u84 84) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1787,(R Z5960 u68 68),Z1787,Z1787⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7578 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R Z675 u16 16),(R (R (R (R Z5291 u63 63) u86 86) u109 109) u127 127),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z2041,Z6284,Z2041,Z2041⟩,(R u126 Z3306 126),Z4554⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,(R Z6680 u104 104),Z2254,Z2254⟩,Z3531,(R Z4811 u76 76)⟩⟩,⟨⟨⟨Z153,Z4988,Z153,Z153⟩,⟨Z1472,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1472,Z1472⟩,⟨Z2630,(R Z6997 u28 28),Z2630,Z2630⟩,Z3835⟩,⟨⟨(R u65 Z424 65),(R Z5176 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1839 u52 52),Z6029,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2940 57),(R Z7648 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4214 u86 86)⟩,⟨⟨(R u80 Z799 80),Z5436,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u121 Z2112 121),(R Z6464 u98 98),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3353,(R Z4644 u109 109)⟩,⟨⟨(R u71 Z1174 71),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,(R Z6753 u68 68),Z2280,Z2280⟩,Z3615,(R (R Z4845 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5050 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u116 (R u114 Z2703 114) 116),Z7167,(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,Z3877⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z5230 u86 86) u93 93),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6124,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3032 57),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4356 u117 117)⟩,⟨⟨Z938,(R Z5473 u109 109),Z938,Z938⟩,⟨(R (R Z2188 u98 98) u122 122),Z6529,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3412,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R (R Z1230 u84 84) u86 86),(R (R Z5637 u63 63) u127 127),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2348,(R (R Z6829 u28 28) u68 68),Z2348,Z2348⟩,Z3663,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5099 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1654 u94 94),(R (R Z5851 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2786 62),(R (R Z7265 u98 98) u99 99),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4024 u76 76)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z5257 u63 63) u86 86) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z6208 u99 99),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u116 Z3117 116),(R (R Z7799 u98 98) u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4472⟩,⟨⟨Z1046,(R (R Z5517 u93 93) u117 117),Z1046,Z1046⟩,⟨(R Z2237 u99 99),Z6592,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3446,(R (R Z4769 u76 76) u86 86)⟩,⟨⟨Z1358,(R Z5676 u117 117),Z1358,Z1358⟩,⟨(R u126 Z2394 126),(R (R Z6859 u68 68) u98 98),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3733,(R Z4908 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1369,Z5691,Z1369,Z1369⟩,⟨Z2414,(R Z6870 u68 68),Z2414,Z2414⟩,Z3754⟩,⟨⟨(R u71 Z319 71),(R (R Z5110 u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1674 1),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2828,Z7320,Z2828,Z2828⟩,(R Z4042 u76 76)⟩,⟨⟨Z609,(R Z5265 u86 86),Z609,Z609⟩,⟨(R u7 Z1987 7),Z6244,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7843 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4500 u117 117)⟩,⟨⟨(R (R (R (R Z1074 u81 81) u86 86) u93 93) u117 117),(R Z5523 u93 93),(R (R (R (R Z1074 u81 81) u86 86) u93 93) u117 117),(R (R (R (R Z1074 u81 81) u86 86) u93 93) u117 117)⟩,⟨Z2243,(R Z6620 u98 98),Z2243,Z2243⟩,Z3501,(R (R Z4775 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4959,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1433 90),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u80 Z2487 80),Z6900,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3806⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5148 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1818,(R Z5988 u68 68),Z1818,Z1818⟩,⟨Z2888,(R (R Z7592 u28 28) u104 104),Z2888,Z2888⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R u80 Z689 80),(R (R Z5303 u86 86) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z2047,Z6416,Z2047,Z2047⟩,Z3320,(R (R Z4588 u63 63) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,(R (R Z6721 u28 28) u68 68),Z2259,Z2259⟩,Z3572,(R (R Z4819 u76 76) u93 93)⟩⟩,⟨⟨⟨Z162,Z5000,Z162,Z162⟩,⟨(R u62 Z1516 62),(R Z5783 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2635 u52 52),Z7107,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩,⟨⟨Z436,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z436,Z436⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R (R Z7689 u28 28) u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4322⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z5453 u63 63) u127 127),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z2151,Z6492,Z2151,Z2151⟩,Z3373,(R (R Z4669 u63 63) u127 127)⟩,⟨⟨Z1193,(R (R Z5597 u63 63) u127 127),Z1193,Z1193⟩,⟨(R Z2292 u76 76),(R Z6760 u68 68),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3633,(R Z4852 u76 76)⟩⟩,⟨⟨⟨Z269,(R (R Z5058 u84 84) u86 86),Z269,Z269⟩,⟨Z1606,(R (R Z5828 u109 109) u117 117),Z1606,Z1606⟩,⟨Z2723,Z7224,Z2723,Z2723⟩,(R (R Z3971 u63 63) u127 127)⟩,⟨⟨Z514,(R Z5237 u86 86),Z514,Z514⟩,⟨Z1928,Z6148,Z1928,Z1928⟩,⟨(R u121 Z3048 121),(R (R Z7750 u28 28) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4376 u93 93)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5489,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2206,(R (R Z6544 u28 28) u99 99),Z2206,Z2206⟩,Z3424,(R Z4739 u76 76)⟩,⟨⟨(R u57 Z1248 57),Z5653,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2360 62),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3689,(R (R (R Z4888 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4925 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1375,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1375,Z1375⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6885,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3760⟩,⟨⟨(R u71 Z326 71),(R Z5117 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1713,Z5902,Z1713,Z1713⟩,⟨(R Z2849 u63 63),Z7334,(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z4064⟩,⟨⟨Z625,(R Z5274 u86 86),Z625,Z625⟩,⟨(R u7 Z1996 7),(R Z6256 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3198 126),Z4516⟩,⟨⟨Z1080,(R (R Z5528 u93 93) u117 117),Z1080,Z1080⟩,⟨Z2247,(R Z6640 u99 99),Z2247,Z2247⟩,Z3508,(R (R Z4781 u76 76) u86 86)⟩⟩,⟨⟨⟨Z88,(R Z4967 u93 93),Z88,Z88⟩,⟨Z1455,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1455,Z1455⟩,⟨(R u57 Z2518 57),(R Z6961 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩,⟨⟨(R u1 Z389 1),(R (R Z5161 u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1823,(R (R Z6000 u68 68) u98 98),Z1823,Z1823⟩,⟨(R u116 Z2909 116),(R Z7615 u99 99),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5309 u63 63) u86 86) u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2054,(R Z6432 u104 104),Z2054,Z2054⟩,Z3328,Z4603⟩,⟨⟨(R u71 Z1161 71),(R Z5569 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2269,(R (R Z6726 u68 68) u104 104),Z2269,Z2269⟩,Z3591,(R (R Z4830 u76 76) u109 109)⟩⟩,⟨⟨⟨Z194,Z5019,Z194,Z194⟩,⟨Z1559,(R (R Z5788 u63 63) u127 127),Z1559,Z1559⟩,⟨(R (R Z2665 u99 99) u113 113),(R (R Z7132 u28 28) u104 104),(R (R Z2665 u99 99) u113 113),(R (R Z2665 u99 99) u113 113)⟩,Z3864⟩,⟨⟨Z455,(R Z5210 u86 86),Z455,Z455⟩,⟨Z1893,Z6080,Z1893,Z1893⟩,⟨(R (R u121 (R Z2964 u113 113) 121) u122 122),Z7719,(R (R u121 (R Z2964 u113 113) 121) u122 122),(R (R u121 (R Z2964 u113 113) 121) u122 122)⟩,Z4332⟩,⟨⟨(R u1 Z827 1),(R (R Z5463 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2166,Z6500,Z2166,Z2166⟩,Z3380,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z1203,(R Z5617 u109 109),Z1203,Z1203⟩,⟨Z2304,(R (R Z6772 u68 68) u99 99),Z2304,Z2304⟩,Z3645,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z5068 u84 84) u86 86),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5833 u109 109) u117 117),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2738,Z7245,Z2738,Z2738⟩,(R Z3992 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5242 u86 86),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1948,Z6172,Z1948,Z1948⟩,⟨(R Z3069 u127 127),(R (R Z7759 u28 28) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5502 u63 63) u127 127),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2212,(R Z6560 u28 28),Z2212,Z2212⟩,Z3430,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5662 u63 63) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u62 Z2367 62),(R (R Z6845 u28 28) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3708,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4929 u86 86) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1389,(R Z5709 u109 109),Z1389,Z1389⟩,⟨Z2454,(R Z6891 u28 28),Z2454,Z2454⟩,Z3764⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5124 u84 84),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1735 u50 50),Z5930,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7568 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4092 u109 109)⟩,⟨⟨Z652,(R Z5282 u86 86),Z652,Z652⟩,⟨(R u71 Z2023 71),Z6272,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3303 126),Z4548⟩,⟨⟨Z1129,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1129,Z1129⟩,⟨Z2251,Z6664,Z2251,Z2251⟩,Z3522,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1464,Z5759,Z1464,Z1464⟩,⟨Z2625,(R (R Z6993 u28 28) u98 98),Z2625,Z2625⟩,Z3829⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1831,(R Z6016 u68 68),Z1831,Z1831⟩,⟨(R (R Z2928 u104 104) u118 118),Z7639,(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩,(R Z4204 u86 86)⟩,⟨⟨(R u7 Z723 7),(R Z5429 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2086 57),Z6452,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3341,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R u71 Z1169 71),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2274,(R (R Z6740 u68 68) u98 98),Z2274,Z2274⟩,Z3611,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5038 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1578 u63 63),Z5800,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u116 Z2697 116),(R (R Z7147 u98 98) u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3874⟩,⟨⟨(R u90 Z472 90),(R (R (R Z5221 u63 63) u86 86) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1898,Z6104,Z1898,Z1898⟩,⟨(R u57 Z3020 57),(R (R Z7736 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4342⟩,⟨⟨Z921,Z5470,Z921,Z921⟩,⟨(R Z2185 u122 122),(R Z6516 u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3386,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨Z1217,(R (R Z5624 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2316,(R Z6818 u68 68),Z2316,Z2316⟩,Z3653,(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5093 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u80 Z1642 80),(R (R Z5846 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 Z2774 62),(R Z7253 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4012 u76 76)⟩,⟨⟨Z550,(R Z5248 u86 86),Z550,Z550⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z6193 u28 28),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7767 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4424⟩,⟨⟨Z1032,(R (R Z5508 u63 63) u127 127),Z1032,Z1032⟩,⟨Z2225,Z6580,Z2225,Z2225⟩,Z3441,(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨Z1341,Z5670,Z1341,Z1341⟩,⟨(R u126 Z2390 126),(R (R (R Z6856 u68 68) u98 98) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3715,(R (R Z4904 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4936 u63 63) u86 86) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1393,(R (R Z5716 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R Z2479 u16 16) u64 64),Z6895,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3789⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1788,(R Z5964 u68 68),Z1788,Z1788⟩,⟨(R Z2876 u127 127),(R Z7588 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u80 Z679 80),(R (R Z5294 u86 86) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z2042,Z6292,Z2042,Z2042⟩,(R Z3315 u127 127),(R Z4560 u109 109)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5551 u93 93) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2255,(R Z6688 u104 104),Z2255,Z2255⟩,Z3545,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z155,(R (R Z4990 u63 63) u127 127),Z155,Z155⟩,⟨(R u62 Z1504 62),(R Z5770 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2631,Z7042,Z2631,Z2631⟩,Z3839⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1842 u52 52),Z6031,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2943 57),(R Z7651 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4242 u86 86)⟩,⟨⟨(R u80 Z800 80),Z5440,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u121 Z2117 121),(R Z6468 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u71 Z1175 71),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2282,(R (R Z6754 u28 28) u68 68),Z2282,Z2282⟩,Z3616,(R Z4846 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5814,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R u114 Z2704 114) 116),Z7176,(R u116 (R u114 Z2704 114) 116),(R u116 (R u114 Z2704 114) 116)⟩,Z3878⟩,⟨⟨Z493,(R (R (R Z5231 u86 86) u93 93) u117 117),Z493,Z493⟩,⟨(R (R Z1922 u109 109) u117 117),Z6128,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3033 57),(R (R Z7742 u28 28) u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4358⟩,⟨⟨Z940,Z5478,Z940,Z940⟩,⟨Z2189,Z6532,Z2189,Z2189⟩,Z3413,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R Z1231 u84 84) u86 86),(R (R Z5646 u63 63) u127 127),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u62 Z2351 62),(R (R Z6832 u68 68) u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3670,(R (R (R Z4875 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1659,(R (R Z5852 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u62 Z2787 62),(R (R Z7267 u98 98) u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z570 u28 28),(R Z5258 u86 86),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨(R Z3120 u122 122),(R (R Z7808 u98 98) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4478⟩,⟨⟨Z1047,(R Z5518 u93 93),Z1047,Z1047⟩,⟨(R Z2239 u99 99),Z6600,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3447,(R (R Z4771 u76 76) u86 86)⟩,⟨⟨Z1359,Z5678,Z1359,Z1359⟩,⟨Z2401,(R (R (R Z6864 u68 68) u99 99) u104 104),Z2401,Z2401⟩,Z3735,(R Z4909 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25061 ok25061)
