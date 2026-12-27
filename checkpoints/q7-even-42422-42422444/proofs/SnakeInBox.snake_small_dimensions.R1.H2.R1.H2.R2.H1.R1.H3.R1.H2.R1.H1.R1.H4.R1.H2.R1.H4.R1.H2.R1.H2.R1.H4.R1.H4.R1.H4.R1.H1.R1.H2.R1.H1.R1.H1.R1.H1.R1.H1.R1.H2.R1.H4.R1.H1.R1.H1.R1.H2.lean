import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s41853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 1044942875085275148) (lf 57349)) (node (lf 56628540153895) (lf 14630469716) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 864791190724673590) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 1130488178797658132) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1138699) (lf 14362402902) (lf 7231844337501482516506) (lf 1138699)) (node (lf 24741897609229) (lf 8633895967397272535068) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 1116994970223149114) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007251) (lf 1103489671851704356) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 100064618643510) (lf 7305793455477668479024) (lf 11879587985)) (node (lf 417813) (lf 8264916056523206393896) (lf 417813) (lf 417813)) (node (lf 16644776150) (lf 9150593979034708475980) (lf 16644776150) (lf 16644776150)) (node (lf 3482023) (lf 1130534361642156102) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 117659019165736) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161600707) (lf 8855256905078282829868) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 8855491117547673960538) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 7305703361494888349704) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335429) (lf 3457393) (lf 6272631656766815633428) (lf 1335429)) (node (lf 2751782949) (lf 126458467762266) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 8043744286519220420662) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 138004279754772) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 16643981319) (lf 7453250305681208459296) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 8265006121918684200988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522516036) (lf 1008911876090396736) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147495) (lf 1103490771497566246) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1053954470104891403) (lf 1044957172494745668) (lf 14161240211)) (node (lf 450601) (lf 8855274917277769089064) (lf 450601) (lf 450601)) (node (lf 1126021967331803290) (lf 1008926169741606996) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326223) (lf 1103512765488545886) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 11543543852) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 864785693166534700) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 1117021358502264932) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457353) (lf 1044949471886704648) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7674638249566820237332) (lf 4630585349)) (node (lf 128104984289445) (lf 136355146301546) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449862223) (lf 8634112154473037873206) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235982) (lf 1130491477735243802) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 253963) (lf 774711497837576199) (lf 7674638258362913259556) (lf 253963)) (node (lf 91882494649641645491191848) (lf 1080949679992766492) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 122610110881991) (lf 8855419045659984740416) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161176) (lf 1130525563669954602) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777044239291965446) (lf 1053962168901124186) (lf 1071984269159415896) (lf 10256777044239291965446)) (node (lf 1126002723126591642) (lf 1035920280117739560) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025195735) (lf 1080992560946430036) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522845) (lf 8191020976244990836744) (lf 3522845) (lf 3522845))) (node (node (lf 123156108116112) (lf 136351656640566) (lf 123156108116112) (lf 123156108116112)) (node (lf 5436399625) (lf 94564711563308) (lf 5436399625) (lf 5436399625)) (node (lf 131407143526567) (lf 1103475376321282056) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 7674512144379207122956) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 10469212171) (lf 8191327227616722354196) (lf 188423)) (node (lf 90068884532267570048622602) (lf 7527046286976412385308) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583965261) (lf 8265105217603160948794) (lf 7583965261) (lf 7583965261)) (node (lf 132507057660081) (lf 1130493677161185312) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731789) (lf 837764098019508268) (lf 7231916401692590342182) (lf 2214731789)) (node (lf 1080969475564863656) (lf 9150593952646429409308) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9076798001593970114710) (lf 1035940071327039564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636552814) (lf 1130534360165761072) (lf 25636552814) (lf 25636552814))) (node (node (lf 85232590957988797898440714) (lf 112160655638556) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1523894) (lf 1053934678895788072) (lf 1523894) (lf 1523894)) (node (lf 1585320401457250336) (lf 8855473100950141190230) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457325) (lf 7674584199774221926408) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 9150566939844758159404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880550) (lf 1130485979237498892) (lf 136355549880550) (lf 136355549880550)) (node (lf 3342687) (lf 7231844329804901122060) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548869) (lf 3457387) (lf 8191029990041315360788) (lf 548869)) (node (lf 88859811120685952419553286) (lf 15704342612) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495239061920104516) (lf 918834386253217846) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9224435015574619766954) (lf 1103473178103300116) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 614411) (lf 15033171979) (lf 7453223280784909303834) (lf 614411)) (node (lf 11068316686594672508940) (lf 7896044218846057807900) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5704933443) (lf 8855491099955487916090) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 1130514568150859812) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 981886982677020730) (lf 7674737355146901635140) (lf 1204243)) (node (lf 303125) (lf 8855211866882985787432) (lf 303125) (lf 303125)) (node (lf 52232909905995) (lf 1117004865827799116) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 138004280197194) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799912972) (lf 126455112319016) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8338874188302428700867) (lf 7896044227642150830124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 1053965465221365856) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7305793433487435923464) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3391859) (lf 7674584206371291693076) (lf 1597575)) (node (lf 2751782921) (lf 15033204832) (lf 2751782921) (lf 2751782921)) (node (lf 1062962225558880396) (lf 8855401025763917086774) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449960527) (lf 1130491477466808342) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479093893) (lf 756690508365234204) (lf 6494001601647080685604) (lf 112710479093893)) (node (lf 3288719403) (lf 9150449837458353291292) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522401300) (lf 1080969471202066496) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 974935) (lf 1103500667102363686) (lf 974935) (lf 974935))) (node (node (lf 5704491029) (lf 6711574539) (lf 8191291226307494019142) (lf 5704491029)) (node (lf 991297) (lf 864783494143279144) (lf 991297) (lf 991297)) (node (lf 53332690034775) (lf 1117012562409111636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 5903588682303826657288) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 136350985551916) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 918828887621337132) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219110) (lf 9150666053121420951658) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260747) (lf 1044957168468213768) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 7453367392674450538516) (lf 9463472261)) (node (lf 1044931881915957412) (lf 7084306414808068325404) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040730831) (lf 864793389747929146) (lf 16040730831) (lf 16040730831)) (node (lf 202317723713616) (lf 1130496975293464602) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 385055) (lf 864783496760524840) (lf 8191237164420267802660) (lf 385055)) (node (lf 91882494649641645356941328) (lf 8634040082585348653084) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 135804250415255) (lf 8634085138372831739968) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905708437720) (lf 1103489672657010736) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117657878806662) (lf 1053965465221333003) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094124061) (lf 8486466136592473571368) (lf 4094124061) (lf 4094124061)) (node (lf 1008928926708973774) (lf 8634058128869695373398) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277089) (lf 7674521149379438624776) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (node (lf 5973254153) (lf 1116987273641623596) (lf 5973254153) (lf 5973254153)) (node (lf 131407143297191) (lf 1130511267736879112) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 8781316788803793485836) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1237127) (lf 11543830572) (lf 7305793441184017317910) (lf 1237127)) (node (lf 129205167038635) (lf 8486276978811053899804) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553901350691461298487312) (lf 8855401027962940342330) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1085498367919390896) (lf 1103490771094913056) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473609) (lf 94563637493771) (lf 7674728331454972461094) (lf 3288473609)) (node (lf 1466419) (lf 1116978477548732444) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 8043744298613848326220) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 1103500669115629636) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 123155772080156) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441187618913386528) (lf 8855473075661373751336) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025113761) (lf 9150666042126304673878) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 6494001586253917896712) (lf 3211569) (lf 3211569))) (node (node (lf 6778331173) (lf 131954281152576) (lf 6778331173) (lf 6778331173)) (node (lf 120410282221763) (lf 8855446056262632734764) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355549880488) (lf 1130494775330652172) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473761) (lf 7305649320498383061004) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286731) (lf 3211631) (lf 7231817312605183361044) (lf 286731)) (node (lf 127005875298467) (lf 123159664394326) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 963870381587464246) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726061) (lf 1130500273425743892) (lf 15906726061) (lf 15906726061))) (node (node (lf 1663115) (lf 1138788) (lf 7453250302382673575962) (lf 1663115)) (node (lf 97318390292621) (lf 8486340029205837201436) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 7896125303430559924288) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 1103503965503078436) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 105559827677191) (lf 8781541999571487998020) (lf 10134659219)) (node (lf 3691307031) (lf 8043600163634562908200) (lf 3691307031) (lf 3691307031)) (node (lf 1558297154224209946) (lf 9150666036628746534988) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195149) (lf 134705745363024) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 100067101294636) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778691653) (lf 8633913990591875072044) (lf 6778691653) (lf 6778691653)) (node (lf 55531981545509) (lf 8855473106447699329120) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162439) (lf 8781532959386884407304) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3539315) (lf 1044926382947483668) (lf 1335443)) (node (lf 3288670217) (lf 136354475212896) (lf 3288670217) (lf 3288670217)) (node (lf 5436465223) (lf 9150566945342316298294) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 1103478675795738646) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7526974222789667537028) (lf 85767544340491) (lf 1044926384021225508) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8633995046589074866204) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 963875880085143616) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 138004279902246) (lf 16712130791) (lf 16712130791))) (node (node (lf 10470203538) (lf 1053959969609433174) (lf 8781623065464292442182) (lf 10470203538)) (node (lf 33539064422427) (lf 8043699242826365239336) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338135) (lf 1117015860944044116) (lf 6510338135) (lf 6510338135)) (node (lf 3244315) (lf 7231754255613330292744) (lf 3244315) (lf 3244315))) (node (node (lf 87046201075363972919820304) (lf 12214501430) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 918828888695078956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 1130485978969063432) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391821) (lf 5903624713299868942348) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 1044942875622146068) (lf 10000375941)) (node (lf 1044931881915941000) (lf 8264898035527627112476) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14966972615) (lf 8265060181606887161914) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107241) (lf 1130514567479771162) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187979) (lf 92365687947275) (lf 7969885242734605287460) (lf 1187979)) (node (lf 106114751766673) (lf 8486484144393913319452) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 1116998268758032448) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056411) (lf 1130514568956166192) (lf 2056411) (lf 2056411))) (node (node (lf 32437673631771) (lf 1080992560946429959) (lf 32437673631771) (lf 32437673631771)) (node (lf 499757) (lf 8634058103580927934504) (lf 499757) (lf 499757)) (node (lf 122610177982670) (lf 8486511197877514797142) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227943) (lf 6125039683181291503624) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 1477229061658411016) (lf 8634040091381441675308) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 8781695141208057757862) (lf 1103500665089097736) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359067) (lf 6272586616372495335436) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2751602697) (lf 12482723847) (lf 8191246163922941165590) (lf 2751602697)) (node (lf 1053944578930204810) (lf 6863008536317934354460) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 132506252353741) (lf 1008908577824047162) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 1130517866417356832) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 94564711235595) (lf 8191246172719034187814) (lf 5436219409)) (node (lf 12550856883) (lf 9150638988642703196188) (lf 12550856883) (lf 12550856883)) (node (lf 6510288981) (lf 981896875664425036) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 1103512763743715396) (lf 3227907) (lf 3227907))) (node (node (lf 981886983818403978) (lf 131951865233436) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4765294659) (lf 7527091331768779194412) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 9150593986731289870426) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375413) (lf 7969741112153366380552) (lf 3375413) (lf 3375413))) (node (node (lf 95119098552453) (lf 119860458373196) (lf 95119098552453) (lf 95119098552453)) (node (lf 129207314800843) (lf 1116987273641754668) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 1130514566540247052) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391845) (lf 7453232280287582666764) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 6272613642368306118676) (lf 77978150488493595035746308)) (node (lf 1035927981128999046) (lf 131955757547606) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130305886871693) (lf 1035927976699134006) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218401956012) (lf 1130517865612050452) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 80999653353768227677749252) (lf 15704580202) (lf 6125057710773940551712) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 7527136358968959959068) (lf 130304007577765) (lf 130304007577765)) (node (lf 981902380672499858) (lf 8633995066380284166208) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 112159246417996) (lf 8781587035567761784900) (lf 10403111059)) (node (lf 16577388711) (lf 8043618178033072422952) (lf 16577388711) (lf 16577388711)) (node (lf 122610245001371) (lf 1035945568885194836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 138004280311896) (lf 3211535) (lf 3211535))) (node (node (lf 86321998758028) (lf 11543412780) (lf 86321998758028) (lf 86321998758028)) (node (lf 112163408068740) (lf 864785692092792876) (lf 112163408068740) (lf 112163408068740)) (node (lf 195719848296484) (lf 9150666047623862812768) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293511) (lf 1044943974328483848) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 3424633) (lf 7674611227969055965204) (lf 1089541)) (node (lf 97318121824393) (lf 16643981412) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989323) (lf 8855446061760190873654) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 1130517865746268182) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 139275) (lf 1053928083772227612) (lf 8191120070829955956772) (lf 139275)) (node (lf 62125695672361) (lf 1008892084881096732) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038389123694614) (lf 8265123235300205346880) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 1103490771766001706) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1035947770391609434) (lf 1044953874765119568) (lf 1237015)) (node (lf 11584825526706189451290) (lf 963862685006069800) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087631) (lf 136347495727188) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 6493920521460625080328) (lf 3391773) (lf 3391773))) (node (node (lf 123705863938193) (lf 12214632502) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436399685) (lf 9150503889449974857772) (lf 5436399685) (lf 5436399685)) (node (lf 131407277777063) (lf 1103472077786349576) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539277) (lf 6493920523659648335884) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 8191246162823429537812) (lf 13221666949)) (node (lf 58827831894059) (lf 9150341751067296202780) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 1008908577555513402) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 134705744920602) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1695879) (lf 1035920282600914984) (lf 8191264186018032074788) (lf 1695879)) (node (lf 132504104607913) (lf 1008892085149630492) (lf 132504104607913) (lf 132504104607913)) (node (lf 8191327264458147414166) (lf 9150639008433912496192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007277) (lf 1130522265537675312) (lf 2007277) (lf 2007277))) (node (node (lf 50031738740763) (lf 94568469331996) (lf 50031738740763) (lf 50031738740763)) (node (lf 12886425782) (lf 8486511172588747358248) (lf 12886425782) (lf 12886425782)) (node (lf 53332689952801) (lf 1053959967663226966) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 6493992579054663139336) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 112163071557696) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 981879283478380588) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905372803303) (lf 138004279656456) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490139) (lf 8781343810401557757964) (lf 3490139) (lf 3490139)))) (node (node (node (lf 756683911430455428) (lf 12886040640) (lf 8781623039076013375510) (lf 756683911430455428)) (node (lf 26941055131685) (lf 8043600157037493141532) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670284) (lf 9150593969139103825978) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1666396739890462770) (lf 1130534359092019232) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940557) (lf 1053936880133685292) (lf 1044942877098541098) (lf 14026940557)) (node (lf 12550824083) (lf 7084324435803647606824) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 1008918473428697164) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293443) (lf 1130522267014070342) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 102265856147496) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8264961094718503436332) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 1117012562409193562) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 7231889363602151653384) (lf 3522869) (lf 3522869))) (node (node (lf 92370051022980) (lf 128656551526476) (lf 92370051022980) (lf 92370051022980)) (node (lf 8634058124478226456714) (lf 9150638997438796218412) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307900137643) (lf 138004279689228) (lf 130307900137643) (lf 130307900137643)) (node (lf 3539301) (lf 7674611223571009454092) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 1044946173620207628) (lf 90117)) (node (lf 88858040197222780681601030) (lf 15033172052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 918834385179476022) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498250) (lf 1103469879568367636) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 106507) (lf 14630838362) (lf 7305631313796454940698) (lf 106507)) (node (lf 33538393350181) (lf 8855256896282189807644) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 8634112156672061128762) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 1130511269615927332) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 1035927978913873974) (lf 7674728336952530599984) (lf 14027071633)) (node (lf 4094058517) (lf 774711501595705384) (lf 4094058517) (lf 4094058517)) (node (lf 136354476007638) (lf 1035940071327170636) (lf 136354476007638) (lf 136354476007638)) (node (lf 3514795) (lf 1130517869235929162) (lf 3514795) (lf 3514795))) (node (node (lf 10478020867438799962132) (lf 119858042454056) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15235342531) (lf 9150404810258172526636) (lf 15235342531) (lf 15235342531)) (node (lf 7181459491) (lf 9150639022727563657306) (lf 7181459491) (lf 7181459491)) (node (lf 3473723) (lf 7453277314084833198088) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597573) (lf 3482023) (lf 6493992585651732906004) (lf 1597573)) (node (lf 22542605918217) (lf 128657491050586) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697860) (lf 963870382527004726) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211023) (lf 1130534358286712852) (lf 7584211023) (lf 7584211023))) (node (node (lf 112710479126669) (lf 16644104312) (lf 7674728328156437577760) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 864776897073512476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522515988) (lf 105559827841088) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147479) (lf 1130512369261789222) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 117656804573268) (lf 1071984267817238596) (lf 7748434236364146507923)) (node (lf 991287) (lf 864783493069537320) (lf 991287) (lf 991287)) (node (lf 1126020317460381850) (lf 119853479051348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162391) (lf 1130534363252768862) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 126455380754476) (lf 2080595991) (lf 2080595991)) (node (lf 6912794691) (lf 8486367059599694495788) (lf 6912794691) (lf 6912794691)) (node (lf 65428391780391) (lf 1117024657037197412) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490121) (lf 8191327221019652587528) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7969786154746709934100) (lf 1409392645)) (node (lf 128104447385737) (lf 136355548954736) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448523) (lf 9150639002936354357302) (lf 14027448523) (lf 14027448523)) (node (lf 131407344877774) (lf 1103472078994309146) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 385035) (lf 774711497837576203) (lf 1044931881579446308) (lf 385035)) (node (lf 91882494582086001678942224) (lf 1116978477548601372) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 9150566950839874437184) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775456473) (lf 134705745051690) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84023517546408279781031942) (lf 123152013983755) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575931) (lf 1053934678895657000) (lf 4362575931) (lf 4362575931)) (node (lf 123710025195727) (lf 1117021358502264916) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 1044916486537379848) (lf 3178785) (lf 3178785))) (node (node (lf 123158188531868) (lf 105565599039546) (lf 123158188531868) (lf 123158188531868)) (node (lf 5973270537) (lf 1035922479140995116) (lf 5973270537) (lf 5973270537)) (node (lf 127008828350631) (lf 1130496974085505032) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 7969660049559096819724) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 10470121500) (lf 1044953870738587668) (lf 319495)) (node (lf 90068884532267569981440010) (lf 774704903452196892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 963872581550260282) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 1130494776672829472) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 864785690750451723) (lf 8191147093527231856678) (lf 3288473613)) (node (lf 1080961228892078224) (lf 1035913683048103964) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 1053954470104957004) (lf 1777753) (lf 1777753)) (node (lf 25636552798) (lf 1130512371275055172) (lf 25636552798) (lf 25636552798))) (node (node (lf 85232590957989897410068490) (lf 10469670940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1080956277062664232) (lf 1581121) (lf 1581121)) (node (lf 1585320401054597152) (lf 9150621006130030886998) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506477) (lf 7969732104954111623176) (lf 3506477) (lf 3506477))) (node (node (lf 6778298403) (lf 12885721152) (lf 6778298403) (lf 6778298403)) (node (lf 113813212455107) (lf 1008900881242652716) (lf 113813212455107) (lf 113813212455107)) (node (lf 1117024664621465768) (lf 1130488178260787212) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375457) (lf 7305631306099873546252) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286727) (lf 3506539) (lf 6051225691885624573972) (lf 286727)) (node (lf 88859811120685952352403462) (lf 16107044948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104460) (lf 8486421108292781178934) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9224444022773874507946) (lf 1130494775867523092) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1155211) (lf 15033524320) (lf 7453232287984164061210) (lf 1155211)) (node (lf 11068316684945203691532) (lf 8043618171436002656284) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5704933395) (lf 9150639005135377612858) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 1103496268921569316) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1008908580441292858) (lf 7969885260326791331908) (lf 1543675923)) (node (lf 4093943829) (lf 9150359772062875484200) (lf 4093943829) (lf 4093943829)) (node (lf 52232909840411) (lf 8634112166567665778764) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 1130534361910591562) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 128654135607336) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 8264979109117012951084) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1080987063388242016) (lf 15772442819) (lf 15772442819)) (node (lf 3408193) (lf 7674728314962298044424) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3424627) (lf 7969732111551181389844) (lf 1204363)) (node (lf 3288670245) (lf 126458870415456) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027648652) (lf 981884781036519478) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449960495) (lf 1103472078725873686) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552835717) (lf 774704900767711243) (lf 7231871364596804927524) (lf 112711552835717)) (node (lf 3288719399) (lf 8043699236229295472668) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 1116998268757901376) (lf 1761367) (lf 1761367)) (node (lf 974903) (lf 1130522264866586662) (lf 974903) (lf 974903))) (node (node (lf 5704425477) (lf 128651921014868) (lf 1044949476047454278) (lf 5704425477)) (node (lf 991273) (lf 8633941009990616088616) (lf 991273) (lf 991273)) (node (lf 6510338139) (lf 123152013983828) (lf 6510338139) (lf 6510338139)) (node (lf 3293463) (lf 6051162634893771505672) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293661) (lf 102266795671606) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023044291) (lf 7896125292435443646508) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400238163494748198) (lf 1130480481410842632) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293515) (lf 1071984263790706696) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 7674728321559367811092) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 7527028272577902870556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893198023) (lf 8633941019886220738618) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713584) (lf 1130500273828397082) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 647199) (lf 92368037117992) (lf 1044942876695887908) (lf 647199)) (node (lf 106114751766697) (lf 9150548916650155622428) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631495) (lf 9150593972437638709312) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521933528) (lf 1130511270421233712) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 963870385950048390) (lf 128649974808587) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532541) (lf 8265123222106065813544) (lf 532541) (lf 532541)) (node (lf 123160269373654) (lf 8855419057754612645974) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293473) (lf 8191029983444245594120) (lf 3293473) (lf 3293473))) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (node (lf 5973352457) (lf 8043744281021662281772) (lf 5973352457) (lf 5973352457)) (node (lf 135805189808295) (lf 1130512367248523272) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 7305586270103599759372) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 11543863340) (lf 7674728322658879438870) (lf 1368199)) (node (lf 837764100167843978) (lf 8633850931400998748188) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573325) (lf 8265123232001670463546) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367650955440) (lf 1130512368859136032) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5435957257) (lf 981879282806915083) (lf 7969876236634862157862) (lf 5435957257)) (node (lf 450611) (lf 8634112140179386712092) (lf 450611) (lf 450611)) (node (lf 6510288983) (lf 963882477154910284) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 1130525565414785092) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 10469802012) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953460897) (lf 8855491090059883266088) (lf 12953460897) (lf 12953460897)) (node (lf 123709622460577) (lf 1008926170010091610) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 7231871349203642138632) (lf 3244337) (lf 3244337))) (node (node (lf 6778363941) (lf 136352327729216) (lf 6778363941) (lf 6778363941)) (node (lf 129206375243971) (lf 9150593961442522431532) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 1130496974353940492) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 7453223273088327909388) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3244399) (lf 7305604288900155785236) (lf 548875)) (node (lf 819747502366670982) (lf 14362116182) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130306155323595) (lf 981884780365381686) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177933) (lf 1103489670777962516) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 15436144742) (lf 7674611231267590848538) (lf 1155085)) (node (lf 130304007577771) (lf 8633913981795782049820) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134419) (lf 8043699256020504772672) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1130525563267301412) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 105559827677195) (lf 1044946177378304068) (lf 10403094675)) (node (lf 12282388647) (lf 819747497869492264) (lf 12282388647) (lf 12282388647)) (node (lf 1558295504352788506) (lf 981902372551442516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 138004280246352) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 102266124582956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 8855274919476792344620) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542276) (lf 9150621011627589025888) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 7674737322161552801800) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3252619) (lf 6494019607249497178132) (lf 1597587)) (node (lf 97318121824421) (lf 15435874404) (lf 97318121824421) (lf 97318121824421)) (node (lf 6376005711) (lf 1008906378800791606) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 1130500273559961622) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7527046280383705464964) (lf 981870490002604060) (lf 7231889378995314442276) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 9150503880653881835548) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 8486466149786613104704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 1130534359494672422) (lf 16712130775) (lf 16712130775))) (node (node (lf 10000416900) (lf 1053959967663112203) (lf 1044957172628963398) (lf 10000416900)) (node (lf 32439015923739) (lf 8265060171711282511912) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338127) (lf 126450683117652) (lf 6510338127) (lf 6510338127)) (node (lf 3277083) (lf 5682263782215928414216) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516225552) (lf 117659958689846) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035945575395639430) (lf 8486421102795223040044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608643239) (lf 1130488177992351752) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440973) (lf 6051198665889813790732) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 8781532965983954173972) (lf 11074117765)) (node (lf 1400875) (lf 756690506016423964) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 918836585276473402) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107217) (lf 1130517866014703642) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187975) (lf 92368305684520) (lf 8191246171619522560036) (lf 1187975)) (node (lf 132504104607917) (lf 8634058096983858167836) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068439) (lf 8634112159970596012096) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056379) (lf 1103496269726875696) (lf 2056379) (lf 2056379))) (node (node (lf 50029859676187) (lf 1080992560946429963) (lf 50029859676187) (lf 50029859676187)) (node (lf 499741) (lf 8855419032465845207080) (lf 499741) (lf 499741)) (node (lf 1843297) (lf 8855446079352376918102) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 7231844327605877866504) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 128655343566906) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8855401020266358947884) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 1130522262853320712) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391835) (lf 7231817308207136849932) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740061023700435124228) (lf 12482723851) (lf 8191291199919214952470) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 7527091322972686172188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085556881) (lf 8486511182484352008250) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 1103500666699710496) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 1035922479140667399) (lf 7969930279830390702118) (lf 9731940489)) (node (lf 12282388643) (lf 9150666010240467468316) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 8486484170782192386124) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 1130534361507938372) (lf 3252619) (lf 3252619))) (node (node (lf 981886983751221386) (lf 136349911810076) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033730115) (lf 819749695819005996) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976446263456) (lf 1035947767908565082) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391797) (lf 8191102041038283653128) (lf 3391797) (lf 3391797))) (node (node (lf 774711505958748292) (lf 123158993305676) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129207314768067) (lf 8634112148975479734316) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 1130517865075179532) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424613) (lf 7231889365801174908940) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 7231844334202947633172) (lf 1106053)) (node (lf 1035927981061849222) (lf 136353804124246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 1053942375477051446) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1103500665894404116) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 15704342539) (lf 6272631663363885400096) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 864776895999770652) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 9150503900445091135552) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 1130496976098770982) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 112159514853452) (lf 8191327254005001420868) (lf 12013723795)) (node (lf 16577388695) (lf 837761896379007016) (lf 16577388695) (lf 16577388695)) (node (lf 120410684874907) (lf 1053959967663112276) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 1103512765085892696) (lf 3244303) (lf 3244303))) (node (node (lf 87971467526284) (lf 117659287601196) (lf 87971467526284) (lf 87971467526284)) (node (lf 13222035588) (lf 7896071249239915102252) (lf 13222035588) (lf 13222035588)) (node (lf 1892455) (lf 1053968763756265572) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 8781541966586139164680) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 3449251) (lf 7969759133148945661972) (lf 872488965)) (node (lf 128104984289447) (lf 131956831289446) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731147) (lf 9150593966940080570422) (lf 7449731147) (lf 7449731147)) (node (lf 131957436268774) (lf 1130525562327777302) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 253969) (lf 1053928081825431563) (lf 7231916400593078714404) (lf 253969)) (node (lf 62126769446957) (lf 85768618541084) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110882003) (lf 981890278594658368) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 1130512369530224682) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256632915856606773254) (lf 1053962166686400519) (lf 8781623070961850581072) (lf 10256632915856606773254)) (node (lf 12550824107) (lf 981877083783987240) (lf 12550824107) (lf 12550824107)) (node (lf 6376087583) (lf 1053968763756265556) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 7231790284410349322248) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454621) (lf 126456051843126) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973270597) (lf 963864884029325356) (lf 5973270597) (lf 5973270597)) (node (lf 135805324288199) (lf 1130493675550572552) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 7231790286609372577804) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 1044943975133790228) (lf 13221798021)) (node (lf 58827831861283) (lf 6715389547731715719196) (lf 58827831861283) (lf 58827831861283)) (node (lf 6510223439) (lf 102261292957754) (lf 6510223439) (lf 6510223439)) (node (lf 132507191877809) (lf 138004279803930) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113259362467974) (lf 1053934681110429736) (lf 7969930278730879074340) (lf 113259362467974)) (node (lf 132503030800529) (lf 8486511165991677591580) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798002144061571222) (lf 9150666030031676768320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16779215084) (lf 1103503966308384816) (lf 16779215084) (lf 16779215084))) (node (node (lf 50031738707987) (lf 100066027552796) (lf 50031738707987) (lf 50031738707987)) (node (lf 12886425782) (lf 8855446054063609479208) (lf 12886425782) (lf 12886425782)) (node (lf 53332287299617) (lf 1080981565830103126) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 7231862342004387381256) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 12885590080) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 8486484153190006341676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404841) (lf 1130534357481406472) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162463) (lf 6051252709085342334988) (lf 3162463) (lf 3162463)))) (node (node (node (lf 92368171745412) (lf 1106004) (lf 6051252716781923729434) (lf 92368171745412)) (node (lf 33538393350187) (lf 8264961085922410414108) (lf 33538393350187) (lf 33538393350187)) (node (lf 1008921229322190992) (lf 1035930175722520634) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023669) (lf 1130494776941264932) (lf 2023669) (lf 2023669))) (node (node (lf 10805715081) (lf 1080958476085461003) (lf 1044943976610185258) (lf 10805715081)) (node (lf 837769598262853778) (lf 774711500521963560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354476007638) (lf 8486511192379956658252) (lf 136354476007638) (lf 136354476007638)) (node (lf 3318163) (lf 1130525565549002822) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 105564391079976) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 819749696892747820) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 8634112174264247173210) (lf 7181475939) (lf 7181475939)) (node (lf 3178809) (lf 7453250292487068925960) (lf 3178809) (lf 3178809))) (node (node (lf 94569074278532) (lf 131955086458956) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634058123378647646346) (lf 9150666019036560490540) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 1130534357749841932) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359079) (lf 8191120057635816423436) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 8781559983183671934988) (lf 155653)) (node (lf 88859811084653856798556166) (lf 819284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 8043699250522946633782) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498218) (lf 1130491477332590612) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 221195) (lf 15033171975) (lf 6272631660065350516762) (lf 221195)) (node (lf 26941055082509) (lf 7084387479601361141788) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 8855473085556978401338) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1103490771363348516) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 864793387331960843) (lf 7674737344151785357360) (lf 14027202705)) (node (lf 499749) (lf 8486276985408123666472) (lf 499749) (lf 499749)) (node (lf 16644833497) (lf 1053954470105088076) (lf 16644833497) (lf 16644833497)) (node (lf 3383707) (lf 1130522267282505802) (lf 3383707) (lf 3383707))) (node (node (lf 10478020867438799962124) (lf 123156577386536) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161633475) (lf 7084387488397454164012) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 9150666044325327929434) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 7674638242969750470664) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204359) (lf 3506545) (lf 7231862348601457147924) (lf 1204359)) (node (lf 3288670247) (lf 131956025983066) (lf 3288670247) (lf 3288670247)) (node (lf 936861435992506508) (lf 8486466144289054965814) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449960551) (lf 1130488178931875862) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552868493) (lf 16643981323) (lf 1044953871543894048) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 8633941003393546321948) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544182333624451366932) (lf 1035933474257272896) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147447) (lf 1130514568285077542) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 123151745449995) (lf 1044946177512521798) (lf 1220629)) (node (lf 8120623145) (lf 8043645199630836695080) (lf 8120623145) (lf 8120623145)) (node (lf 9224371956382669815962) (lf 1053962166686400596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 5460866824533992112136) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 128654404042796) (lf 6375596059) (lf 6375596059)) (node (lf 6912925767) (lf 8633941012189639344172) (lf 6912925767) (lf 6912925767)) (node (lf 61029808136231) (lf 8855491124144743727206) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 1044953869933281288) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 1044931880505704468) (lf 2483134469)) (node (lf 128104984289417) (lf 6346436651858344083484) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027448519) (lf 864793388674187322) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 1130493676758532122) (lf 1974385) (lf 1974385))) (node (node (lf 253959) (lf 774711504212951080) (lf 7305793448880598712356) (lf 253959)) (node (lf 91882494649641645491191824) (lf 8265105201110486532124) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804250415303) (lf 1008911876358930496) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521933528) (lf 138004279935018) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 118209782145171) (lf 1035951068926492768) (lf 118209782145171) (lf 118209782145171)) (node (lf 499771) (lf 1116985074618368040) (lf 499771) (lf 499771)) (node (lf 123710025162959) (lf 1117024657037197396) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211553) (lf 7231799291609604079624) (lf 3211553) (lf 3211553))) (node (node (lf 1008911880453062800) (lf 112162668904506) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973352517) (lf 1053936877918912556) (lf 5973352517) (lf 5973352517)) (node (lf 135805726941383) (lf 1103478674856214536) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 8191020978444014092300) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 11275395112) (lf 8781623037976501747732) (lf 581639)) (node (lf 102815948431523) (lf 8043555121041219354652) (lf 102815948431523) (lf 102815948431523)) (node (lf 7584096337) (lf 8486466146488078221370) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367919587536) (lf 1130496975696117792) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5435957261) (lf 918828887084204043) (lf 1044931881713664038) (lf 5435957261)) (node (lf 1080969475564863632) (lf 1053928081826021404) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287348821) (lf 1080976068271833164) (lf 53332287348821) (lf 53332287348821)) (node (lf 25636487262) (lf 1130514570298343492) (lf 25636487262) (lf 25636487262))) (node (node (lf 102814874558611) (lf 117658213859356) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362575921) (lf 1116985074618499112) (lf 4362575921) (lf 4362575921)) (node (lf 123710025179345) (lf 8855491115348650704982) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522861) (lf 8191093033839028895752) (lf 3522861) (lf 3522861))) (node (node (lf 3020234789) (lf 126456722931776) (lf 3020234789) (lf 3020234789)) (node (lf 120410416455883) (lf 8486511174787770613804) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033582760) (lf 1130491476795719692) (lf 131957033582760) (lf 131957033582760)) (node (lf 3408225) (lf 6272631652368769122316) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548871) (lf 3539307) (lf 6125012668180596998164) (lf 548871)) (node (lf 100616656707747) (lf 16643981396) (lf 100616656707747) (lf 100616656707747)) (node (lf 1495237412451287052) (lf 8633995060882726027318) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177963) (lf 1130496974890811412) (lf 16175177963) (lf 16175177963))) (node (node (lf 1269899) (lf 1106020) (lf 7231889373497756303386) (lf 1269899)) (node (lf 11068316686594672459788) (lf 8264979100320919928860) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107619411) (lf 9150666026733141884986) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 1130517866685792292) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 102261292744715) (lf 8191246189211708604484) (lf 1812111379)) (node (lf 1387141673934684180) (lf 7527091329569755938856) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1558297154224275530) (lf 8855491109851092566092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293449) (lf 1103500669920936016) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 131952670539816) (lf 88521223397517) (lf 88521223397517)) (node (lf 5704884293) (lf 837764095402262572) (lf 5704884293) (lf 5704884293)) (node (lf 15772442787) (lf 1117015860944076896) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 7969876220142187741192) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3473779) (lf 7305658332095684329492) (lf 1335435)) (node (lf 26940786647049) (lf 128657893703776) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 8634058111277509328950) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 1130493676490096662) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552966797) (lf 774704907143184412) (lf 7674593222366639472676) (lf 112711552966797)) (node (lf 7449485359) (lf 8265060165114212745244) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 8043744292016778559552) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 1130525563401519142) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771907383428) (lf 128649974677515) (lf 8191327255104513048646) (lf 85771907383428)) (node (lf 1405189058732671016) (lf 9150449844055423057960) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 53332690034719) (lf 1053965465221333076) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326231) (lf 6272523563778688778248) (lf 3326231) (lf 3326231))) (node (node (lf 10625612834976808796176) (lf 105565330604086) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127008023109831) (lf 8043699245025388494892) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012120989734) (lf 1103463281693196296) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342667) (lf 5534689831825006821388) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 7969876226739257507860) (lf 11074084997)) (node (lf 1044928033423917192) (lf 756690504942682140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966972619) (lf 8855301948771138011194) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792661942320) (lf 1130511268944838682) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647215) (lf 963862688294420520) (lf 8781532974780047196196) (lf 647215)) (node (lf 97318390276241) (lf 8265123215508996046876) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976631447) (lf 1053947873035321408) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905574121688) (lf 1103490772168654896) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 117659959222406) (lf 131948912345099) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575917) (lf 981877084455125032) (lf 4362575917) (lf 4362575917)) (node (lf 123160269373646) (lf 9150566962934502342742) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162407) (lf 5903651732698609958920) (lf 3162407) (lf 3162407))) (node (node (lf 2885984291) (lf 123157785346106) (lf 2885984291) (lf 2885984291)) (node (lf 1477229061658427460) (lf 8265105209906579554348) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 9076870068535266394310) (lf 1130514566271811592) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 6051225687487578062860) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 12214919222) (lf 8781532967083465801750) (lf 1630343)) (node (lf 1053944578930204834) (lf 8855211860285916020764) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 132505178595533) (lf 8486484160886587736122) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085497268139327664) (lf 1130514567882424352) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288604689) (lf 981879286095626284) (lf 7674737338654227218470) (lf 3288604689)) (node (lf 483379) (lf 8855473069064303984668) (lf 483379) (lf 483379)) (node (lf 66526963769431) (lf 9150548943038434689100) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 134705745264708) (lf 3195139) (lf 3195139))) (node (node (lf 837755303000948874) (lf 126454307012636) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953452704) (lf 9150638995239772962856) (lf 12953452704) (lf 12953452704)) (node (lf 123709958062288) (lf 8634085152666482901082) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309873) (lf 7305658325498614562824) (lf 3309873) (lf 3309873))) (node (node (lf 6778298373) (lf 13690896460) (lf 6778298373) (lf 6778298373)) (node (lf 129207314784459) (lf 1035922479141126188) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 1130500272888872972) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 7674584201973245181964) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 6051252713483388846100) (lf 286739)) (node (lf 1035920284480454790) (lf 126458199326806) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 1008906378532257846) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177901) (lf 1130514567077117972) (lf 16175177901) (lf 16175177901))) (node (node (lf 42333143932933) (lf 15435874315) (lf 7453376403172240179226) (lf 42333143932933)) (node (lf 95119232770189) (lf 8855274910680699322396) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 8265060184905422045248) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 134705745002532) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1053947874981527616) (lf 7969930296323065118788) (lf 12013707411)) (node (lf 12282388631) (lf 7084387486198430908456) (lf 12282388631) (lf 12282388631)) (node (lf 122610245066955) (lf 1008923970718318676) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 1130534362313244752) (lf 3293453) (lf 3293453))) (node (node (lf 87971467575444) (lf 105564659515436) (lf 87971467575444) (lf 87971467575444)) (node (lf 13691822274) (lf 9150422824656682041388) (lf 13691822274) (lf 13691822274)) (node (lf 195719848542244) (lf 8855491120846208843872) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227975) (lf 7969885227341442498568) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 3375481) (lf 7231889370199221420052) (lf 1597603)) (node (lf 92919941079177) (lf 15704342628) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449747535) (lf 8486511180285328752694) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090831) (lf 1130512368188047382) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7527046286980976582794) (lf 1035913685531148316) (lf 7453250307880231714852) (lf 7527046286980976582794)) (node (lf 1450033) (lf 963856087936303132) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8634040102376557953088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 1130500274902138922) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 1008926172627337306) (lf 1071984267951456326) (lf 85771907383428)) (node (lf 1414163272303001642) (lf 918826689671823400) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6510338079) (lf 128649974808660) (lf 6510338079) (lf 6510338079)) (node (lf 3326235) (lf 5903624711100845686792) (lf 3326235) (lf 3326235))) (node (node (lf 10625756967207516209168) (lf 119858981978166) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1035945575865442438) (lf 8633995055385167888428) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726957799) (lf 1103469878763061256) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 6124985642184786214924) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 7674737328758622568468) (lf 13221601413)) (node (lf 58827026571307) (lf 8633832917002489233436) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 8486421110491804434490) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 1130522264061280282) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695889) (lf 1035920282332479528) (lf 1044943976207532068) (lf 1695889)) (node (lf 132503030833297) (lf 8855419025868775440412) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804116066455) (lf 9150620994035402981440) (lf 135804116066455) (lf 135804116066455)) (node (lf 3113020) (lf 1130517867491098672) (lf 3113020) (lf 3113020))) (node (node (lf 50029725442067) (lf 1117021359509012586) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094009373) (lf 9150566937645734903848) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 9150593984532266614870) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 6125057697579801018376) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 9150548925446248644652) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870068535266164902) (lf 1130525561388253192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440987) (lf 7305604284502109274124) (lf 3440987) (lf 3440987)))) (node (node (node (lf 756683911430455428) (lf 12483387450) (lf 8781587010278994346006) (lf 756683911430455428)) (node (lf 1053944578863022218) (lf 819740899725983772) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132505178579089) (lf 8634085135074296856634) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 1130525562998865952) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 1035922481624170540) (lf 8191291208715307974694) (lf 10805715085)) (node (lf 12282388627) (lf 6715389554328785485864) (lf 12282388627) (lf 12282388627)) (node (lf 8120901717) (lf 8634058123372137234508) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 1130514570432561222) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 7896026213243641315372) (lf 5033746499) (lf 5033746499)) (node (lf 123709555343520) (lf 1053962166686482522) (lf 123709555343520) (lf 123709555343520)) (node (lf 3424565) (lf 1044926382142177288) (lf 3424565) (lf 3424565))) (node (node (lf 94569275629730) (lf 13691027532) (lf 94569275629730) (lf 94569275629730)) (node (lf 8043708269824413548682) (lf 8855473077860397006892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545428901930) (lf 1103500665357533196) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457381) (lf 7305676342096147333132) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 7305631310497920057364) (lf 1138821)) (node (lf 1384489) (lf 123159932829786) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1080963973643927606) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 1103503964429336596) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017446539126980612) (lf 15704612970) (lf 7231862355198526914592) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 7896071240443822080028) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 963875879145603136) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 1130500274633703462) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 112159246549068) (lf 1044953873959813188) (lf 14161207443)) (node (lf 1107986125593821334) (lf 8486340035802906968104) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126021967331868874) (lf 1080981565829988436) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260687) (lf 1130534362850115672) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 119858310889516) (lf 2214846491) (lf 2214846491)) (node (lf 112163408068740) (lf 8043645201829859950636) (lf 112163408068740) (lf 112163408068740)) (node (lf 61029808365639) (lf 1080990361923141732) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408201) (lf 1044946173351772168) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1044928581970771988) (lf 1409359877)) (node (lf 128104447402121) (lf 136354877866086) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989319) (lf 1035927976699265078) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796814) (lf 134705744887830) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 385041) (lf 1053928084040663068) (lf 7305703376888051138596) (lf 385041)) (node (lf 62125695672337) (lf 1035913683047972892) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748167) (lf 8486484164185122619456) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 1130514568553513002) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 1053962168632688730) (lf 8781650092559614853200) (lf 10256777031044682629126)) (node (lf 12550824091) (lf 1008898681950863400) (lf 12550824091) (lf 12550824091)) (node (lf 6376054815) (lf 1080990361923141716) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 7305577260705321746440) (lf 3473693) (lf 3473693))) (node (node (lf 123708011454609) (lf 128655075131446) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294601) (lf 981879282807242796) (lf 4765294601) (lf 4765294601)) (node (lf 128108608413863) (lf 1103473177297993736) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 7305577262904345001996) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7674755343157132083220) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 6862963500321660567580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 1053944574500307002) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 1130534358689366042) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187857) (lf 819749693805658123) (lf 8781587017975575740452) (lf 1187857)) (node (lf 132504104607889) (lf 8634085118581622439964) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076770979996205891734) (lf 1008918473160163404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986864223) (lf 1130525564072607792) (lf 7986864223) (lf 7986864223))) (node (node (lf 85231410240267290920763402) (lf 102265050841116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1573050) (lf 9150593959243499175976) (lf 1573050) (lf 1573050)) (node (lf 1585320401457315920) (lf 1117010363385938006) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309867) (lf 7305649318299359805448) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 117660629778496) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 8634058105779951190060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915945) (lf 1103463281961631756) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211615) (lf 6125039685380314759180) (lf 3211615) (lf 3211615)))) (node (node (node (lf 92368641532038) (lf 688139) (lf 6125039693076896153626) (lf 92368641532038)) (node (lf 26941055131661) (lf 819740900799725596) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823360118928) (lf 1053944574500438074) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056437) (lf 1130496975964553252) (lf 2056437) (lf 2056437))) (node (node (lf 11879456905) (lf 1080958477897957420) (lf 7674755355251759988778) (lf 11879456905)) (node (lf 499763) (lf 7895981175048344272936) (lf 499763) (lf 499763)) (node (lf 15034163414) (lf 8634085144969901506636) (lf 15034163414) (lf 15034163414)) (node (lf 3350935) (lf 134705745281094) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 112161460944936) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 8486322023603420708908) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 8855473103149164445786) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 1044928581165465608) (lf 3359035) (lf 3359035))) (node (node (lf 94569275629700) (lf 136353133035596) (lf 94569275629700) (lf 94569275629700)) (node (lf 8634058124478159274122) (lf 864791189650931766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 1130485979774369812) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408231) (lf 1044928581433901068) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 7305586274501646270484) (lf 286725)) (node (lf 88859811120682653817520134) (lf 15435874388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1103472078591655956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 352267) (lf 15033491552) (lf 7231862351899992031258) (lf 352267)) (node (lf 11068316686594672508964) (lf 837755298235498524) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6107603027) (lf 9150620990736868098106) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 1130512369127571492) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 102260219002891) (lf 1044953872617635888) (lf 7674638256168252833928)) (node (lf 499733) (lf 8633850937998068514856) (lf 499733) (lf 499733)) (node (lf 1794139) (lf 1080976068271964236) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1130525565817438282) (lf 3178761) (lf 3178761))) (node (node (lf 10478020865789331144716) (lf 11275108392) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15235375299) (lf 7527109346167288709164) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 1035951066443448416) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 1044931879700398088) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3359091) (lf 7305649324896429572116) (lf 1335431)) (node (lf 26940786663433) (lf 136354072559706) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027697804) (lf 8634040096878999814198) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 61030076833839) (lf 1103469879702585366) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95118293049477) (lf 16644137080) (lf 8781650066171335786528) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 8855301932278463594524) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531270608053633044) (lf 1053947873035190336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 974951) (lf 1130517866820010022) (lf 974951) (lf 974951))) (node (node (lf 5704425491) (lf 9060515924) (lf 7969930297422576746566) (lf 5704425491)) (node (lf 532521) (lf 8265006128515753967656) (lf 532521) (lf 532521)) (node (lf 1826911) (lf 1080983764853276756) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 5682227753418909384712) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 131952938975276) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 9150449846254446313516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 9150639029324633423974) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244363) (lf 8781623031379431981064) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 7305793440084505690132) (lf 4630814725)) (node (lf 792726454291169416) (lf 6862945485923151052828) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966989007) (lf 8265006138411358617658) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 1130494776270176282) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385031) (lf 819747500218302504) (lf 7674728330355460833316) (lf 385031)) (node (lf 91882494649641645491159056) (lf 963856088875843612) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441649815) (lf 8486511185782886891584) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905708437736) (lf 1130534359763107882) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 100065692762246) (lf 1053965467167572064) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094124077) (lf 8043744278822639026216) (lf 4094124077) (lf 4094124077)) (node (lf 122610245099727) (lf 981902373222563926) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244321) (lf 7305586267904576503816) (lf 3244321) (lf 3244321))) (node (node (lf 123158188531856) (lf 12482936890) (lf 123158188531856) (lf 123158188531856)) (node (lf 5436383241) (lf 1080958476085788716) (lf 5436383241) (lf 5436383241)) (node (lf 135805726941351) (lf 1130500272620437512) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 1044916486805815308) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122439) (lf 11275427880) (lf 7231862349700968775702) (lf 1122439)) (node (lf 129204227498147) (lf 774704904525938716) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510223377) (lf 8634040099078023069754) (lf 6510223377) (lf 6510223377)) (node (lf 1085498367919587504) (lf 1130500274231050272) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214731785) (lf 94567060373548) (lf 7305793449980110340134) (lf 2214731785)) (node (lf 1080969475564830864) (lf 1080949679992897564) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 5973401685) (lf 1117004865827668044) (lf 5973401685) (lf 5973401685)) (node (lf 210014640652382) (lf 1130517868833275972) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120407060603027) (lf 119857237147676) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362477601) (lf 8634112146776456478760) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179297) (lf 9150639020528540401750) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 1044925282630533128) (lf 3178801) (lf 3178801))) (node (node (lf 55528357437477) (lf 128655746220096) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206509478091) (lf 8634085127377715462188) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355080093864) (lf 1130493675819008012) (lf 136355080093864) (lf 136355080093864)) (node (lf 3440993) (lf 7231862344203410636812) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3162479) (lf 6272586620770541846548) (lf 155659)) (node (lf 127005875314855) (lf 119861129461846) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495239061920055308) (lf 9150503894947532996662) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906726093) (lf 1103478675661520916) (lf 15906726093) (lf 15906726093))) (node (node (lf 1400971) (lf 819211) (lf 7305676349792728727578) (lf 1400971)) (node (lf 97318390292645) (lf 837755299309240348) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 918839882737614912) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 1103500666968145956) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 1053944574500093963) (lf 1044943978355015748) (lf 1812127763)) (node (lf 1499191) (lf 819747496795750440) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 9150639015030982262860) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 1130525566220091472) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 136350717116456) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778626117) (lf 8486340038001930223660) (lf 6778626117) (lf 6778626117)) (node (lf 1053968771877191842) (lf 8634112177562782056544) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3547567) (lf 1044942874816839688) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3506547) (lf 7969741118750436147220) (lf 1597579)) (node (lf 2751766537) (lf 131956428636256) (lf 2751766537) (lf 2751766537)) (node (lf 5436465227) (lf 8855419040162426601526) (lf 5436465227) (lf 5436465227)) (node (lf 7449927727) (lf 1130496975025029142) (lf 7449927727) (lf 7449927727))) (node (node (lf 6346382602072256233604) (lf 837755301926486044) (lf 8191102056431446442020) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 8486421093999130017820) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 8265105220901695832128) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 134705745018918) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 136348502523988) (lf 1044953874094030918) (lf 85771907383428)) (node (lf 1531963) (lf 918826688598081576) (lf 1531963) (lf 1531963)) (node (lf 53332690001999) (lf 1080987063388209236) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195163) (lf 6493884492663606050824) (lf 3195163) (lf 3195163))) (node (node (lf 10625756950164884652048) (lf 112162400469046) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 963883583311200390) (lf 8265060173910305767468) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777123) (lf 1130484879457419272) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375437) (lf 5682263784414951669772) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 8191237155624174780436) (lf 13221568645)) (node (lf 1044931881915957384) (lf 8043537106642709839900) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040714443) (lf 9150449853951027707962) (lf 16040714443) (lf 16040714443)) (node (lf 202317723467824) (lf 1130512368456482842) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 81605370723245044590002182) (lf 981877087072370728) (lf 7674737337554715590692) (lf 81605370723245044590002182)) (node (lf 132503030833321) (lf 981870487385358364) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653068487) (lf 1080969471202197568) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 1130512369932877872) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 1053968763756265479) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 8486484150990983086120) (lf 4362575901) (lf 4362575901)) (node (lf 123160269340878) (lf 1008923970986836054) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211559) (lf 6051252706886319079432) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 12483067962) (lf 2886000675) (lf 2886000675)) (node (lf 1477229060987322376) (lf 8486466138791496826924) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 9076870068535266394278) (lf 1130517864806744072) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 6125012663782550487052) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 12214255627) (lf 7674737329858134196246) (lf 1122313)) (node (lf 1053936882281627786) (lf 9150359765465805717532) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353743) (lf 8634058113476532584506) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 1103496268653133856) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1008900880973791243) (lf 7969885243834116915238) (lf 5436088337)) (node (lf 3959873587) (lf 8855491083462813499420) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 8265123241897275113548) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 138004280148036) (lf 3219847) (lf 3219847))) (node (node (lf 981870491076804746) (lf 128653330300956) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 6863008545114027376684) (lf 1597507) (lf 1597507)) (node (lf 123709958062240) (lf 8855446081551400173658) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326257) (lf 7674593206973476683784) (lf 3326257) (lf 3326257))) (node (node (lf 95119098552483) (lf 117661435084876) (lf 95119098552483) (lf 95119098552483)) (node (lf 120410416439491) (lf 1053936877919043628) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830516477995) (lf 1130512367516958732) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375461) (lf 7305658327697637818380) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 6125039689778361270292) (lf 548899)) (node (lf 8486322021408760414342) (lf 128657222615126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713566560397) (lf 100062269702198) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 1103496267847827476) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 15436177510) (lf 8781559990880253329434) (lf 42334217805837)) (node (lf 97318390243469) (lf 9150422815860589019164) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 918839883811356736) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 138004279885860) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1053947873035026443) (lf 1044949475913236548) (lf 14161191059)) (node (lf 12282290327) (lf 837761895305265192) (lf 12282290327) (lf 12282290327)) (node (lf 122610245066907) (lf 117654455763028) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 134705745428568) (lf 3162383) (lf 3162383))) (node (node (lf 87971467575436) (lf 112161729380396) (lf 87971467575436) (lf 87971467575436)) (node (lf 112163408068740) (lf 7527136367765052981292) (lf 112163408068740) (lf 112163408068740)) (node (lf 1603336999258325028) (lf 9150639026026098540640) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 8191246156226359771144) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7453250299084138692628) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 16107044964) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302214727) (lf 8634085132875273601078) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 1130514567211335702) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7527046286980775231620) (lf 1053928081825431559) (lf 7674611236765148987428) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 981870486714220572) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511405016791359471638) (lf 9150548936441364922432) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 1130511270018580522) (lf 16577781975) (lf 16577781975))) (node (node (lf 10470203524) (lf 119853479051275) (lf 8191327260602071187536) (lf 10470203524)) (node (lf 1414163272303001626) (lf 8633995053186144632872) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6376087639) (lf 131948912345172) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 6051198663690790535176) (lf 3375389) (lf 3375389))) (node (node (lf 106113677893777) (lf 123157516910646) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486466157489704943750) (lf 8855355984270085161004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 1130491476527284232) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 6272559594774731063308) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 7969885233938512265236) (lf 11074183301)) (node (lf 58827831877675) (lf 8855193845887406506012) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092566125297862) (lf 8855355991966666555450) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 1130525562596212762) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695883) (lf 1035920280117379083) (lf 8781541981979301953572) (lf 1695883)) (node (lf 106114751733905) (lf 9150566931048665137180) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798002144061571270) (lf 8855491103254022799424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056429) (lf 1103500667773452336) (lf 2056429) (lf 2056429))) (node (node (lf 50031738724379) (lf 92369446043676) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953542839) (lf 1008898682219397160) (lf 12953542839) (lf 12953542839)) (node (lf 53332690018337) (lf 1035945568885309526) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 6272631650169745866760) (lf 3326247) (lf 3326247))) (node (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 8265123224305089069100) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 134705744773128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 7453178237092054122508) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79174032212100) (lf 12886007872) (lf 8191327228716233981974) (lf 79174032212100)) (node (lf 1417261) (lf 7896026204447548293148) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 8855446063959214129210) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 134705744969760) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 1053936877918584843) (lf 8191327237512327004198) (lf 11879456909)) (node (lf 12550824099) (lf 6862963506918730334248) (lf 12550824099) (lf 12550824099)) (node (lf 8120967257) (lf 9150566957436944203852) (lf 8120967257) (lf 8120967257)) (node (lf 3285391) (lf 1130517868967493702) (lf 3285391) (lf 3285391))) (node (node (lf 18143888236565) (lf 100066832859176) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8043600165833586163756) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1080983764853358682) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 6494019600652427411464) (lf 3473717) (lf 3473717))) (node (node (lf 774711505958748292) (lf 126457528238156) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8634004080183119200394) (lf 8855491092258906521644) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630361895557480490) (lf 1130525561656688652) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506533) (lf 7453250294686092181516) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 7969714097152671875092) (lf 1204357)) (node (lf 26940786663461) (lf 14630551642) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323533) (lf 1116992771199762486) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211051) (lf 134705744871444) (lf 7584211051) (lf 7584211051))) (node (node (lf 112709673787525) (lf 16107233392) (lf 7231889376796291186720) (lf 112709673787525)) (node (lf 792728653582860428) (lf 8043645193033766928412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 981890277923520576) (lf 48933972254741) (lf 48933972254741)) (node (lf 991351) (lf 1130511269750145062) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 112156897542155) (lf 8781623064364780814404) (lf 12013756563)) (node (lf 532535) (lf 8633913988392851816488) (lf 532535) (lf 532535)) (node (lf 1126021967331868826) (lf 1117010363385823316) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293455) (lf 138004280361054) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (node (lf 13691822212) (lf 8265006130714777223212) (lf 13691822212) (lf 13691822212)) (node (lf 61029808365607) (lf 1117019159478976612) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424585) (lf 7969930263337716285448) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 7231916391796985692180) (lf 2483101701)) (node (lf 97318121808009) (lf 131957099724906) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731143) (lf 1053942375477182518) (lf 7449731143) (lf 7449731143)) (node (lf 131957436268750) (lf 1130534358420930582) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 647185) (lf 1080949679992307723) (lf 7453277329477995986980) (lf 647185)) (node (lf 91880723694654925561987088) (lf 1053928081825890332) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748119) (lf 8634058116775067467840) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147481) (lf 1130517867088445482) (lf 8121147481) (lf 8121147481))) (node (node (lf 10256777044238822162438) (lf 1053962166686400523) (lf 8781650096957661364312) (lf 10256777044238822162438)) (node (lf 12550758555) (lf 92365688307752) (lf 12550758555) (lf 12550758555)) (node (lf 105784551419033653416149022) (lf 1117019159478976596) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 7674512142180183867400) (lf 3490077) (lf 3490077))) (node (node (lf 105563922071696) (lf 131953610063926) (lf 105563922071696) (lf 105563922071696)) (node (lf 5973352519) (lf 1008900880974118956) (lf 5973352519) (lf 5973352519)) (node (lf 131407143526599) (lf 1130494775062216712) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 7453151215494289850380) (lf 3375445) (lf 3375445)))) (node (node (node (lf 73735) (lf 10470088732) (lf 7969930269934786052116) (lf 73735)) (node (lf 90068884478223274941366282) (lf 7084324429206577840156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 8043744288718243676218) (lf 6510223437) (lf 6510223437)) (node (lf 132507057856689) (lf 1103472079396962336) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1140957193) (lf 837764092583575563) (lf 1071984265669754916) (lf 1140957193)) (node (lf 864788446778294416) (lf 8855446047466539712540) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9076798002144061472918) (lf 112156897607756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640652382) (lf 138004279984176) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1573046) (lf 1035920280117870632) (lf 1573046) (lf 1573046)) (node (lf 1585320401457315872) (lf 8634112172065223917654) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391789) (lf 7453223270889304653832) (lf 3391789) (lf 3391789))) (node (node (lf 8338730055520019054755) (lf 119859653066816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 8855419034664868462636) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136905372803241) (lf 1130484879725854732) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 6272613637970259607564) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92368641532036) (lf 1138772) (lf 6272613645666841002010) (lf 92368641532036)) (node (lf 33538124898341) (lf 8486322014807327686684) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080987069898670224) (lf 1080966172667314234) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007267) (lf 1130500274499485732) (lf 2007267) (lf 2007267))) (node (node (lf 14026940553) (lf 963870384875814966) (lf 8191264189316566958122) (lf 14026940553)) (node (lf 417829) (lf 8043555127638289121320) (lf 417829) (lf 417829)) (node (lf 136354476007638) (lf 8855446073854818779212) (lf 136354476007638) (lf 136354476007638)) (node (lf 3416479) (lf 138004280164422) (lf 3416479) (lf 3416479))) (node (node (lf 33537319477269) (lf 11274977320) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624729795) (lf 8633895976193365557292) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 9150621008329054142554) (lf 6778806307) (lf 6778806307)) (node (lf 3391803) (lf 7231916385199915925512) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 14362001492) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 8043645207327418089526) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 1103466581033435156) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424615) (lf 7453277316283856453644) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p41853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51a92bc063044e04ec10192558e5220543a9525381d2494609d8073249f1c8c0fec8410e0d03160fe86d1133a492c0628ec6a49b2154413524b8da61b3c136c08f04e10316903826d249a3c8c043836300d225d43698361061e0c5c7598063039e0abc101874d0ea21bac37987670e360314770924b057d031606282d706d639e492780db085a111c06780ef1e29493e73c808b011a37ec0cb8e5d02f222b2926c087240e09b403480c50da6487c1b0830f062e3acc03181cf055e080c3a886f30e36033c06e924b06d639e407080ef1bf63c54045922d01b63974221850b1e15492e06e80691dc2038c07492499bf6376c922c04900ed490e20a83f8a47f03c478a52118d4e4702136c6d304da0d725c4c109021e48421ecc5691e2909b65c48f231c7e25d406289a10da61b4436786910d0a0d84187831d00d608341368ec7247e39740879247248a0dbc1ec8f0b232302448c843d98d9e0f6447c9242a48b1c9437786ed0e461bac387810f010e018492280390032073474c805700a608d47118dfb1bb6037c0bd8098a48f018409d524580c21c9437786ed03f6491474c81e3003149160fd81ed1d31490e72e86d30d9e0f641ba83d517223c045da815708a229ac920d1c901b548fe36986d1011a05cc00f923e97131b4c3688b890a1639740468173003e00c491fc1131c4607ec1848e98a477080c917c6fb0ea90d0e1a186d4971314ac29b852713421b4c36886cf0d1e1a147858091235e48bc2708ec7179a2e245e8857b0be2200c3828845247639740b8817300660ff4221835d247b06ec2b8523b86621b5291cc857100b212440252358eaa033c37d871ea45b1b4c368922ca45f1b4c3678270818b1b4c06280c9246e39e491e8e5d034638fc0fe923906c20d743b3830f062e0dac3758eb31dc21d341019235245e072476388c504d507f64d0821d247607d60fa802103f948f691b8e79018202ec4d086d30da202340b88173031605d40c6801f0062388c6fd804301321c443778769247208740fb923b83d23a6291cd2371cf2032405d86d306ba0d8c1b582bf1dc148de36986d1033a067c72e8e3f24630234916522f8da608741ae836306c20c3c06480c101761b4436782b5057e0db43b387690dd61bbc3a687112462035c138922f1d8e3c8c223844d1e2a3c2c91a8eb3062e38fc0d18e5d02e2062c0c68e231bf6100c021809ca46b03240629233839e080a918c6d1246239740d181a51c7e3c8c2a885690986134478a8f1d077e3c02918c6d1011a48c4917854d1e4548c636986d102e205cc0dd81191cf2067c71f522f8da61b440d381a51c7e3974916c11902e548ae15f9229819e1d9c913c8410e2d4896120836ca44705d40bb81791c4637ec910c051015d487e36886cf087a10e490ecf01235e3c2a90dc6d306c1486603581d1042501ee033807a9043216c32587018e02208290bc36d06b9485634f86e122a7454c3605213809e45ca908ce5d241f1b4c368920d811a05ca905c4510aa1482634886850639481e369835ca40b1b5c36782d90cce19b42248642a37b13dc23291bca407075c0ec86988e071c0c41f52018d421b028ffc69f0dc547f636086ff106d1dce4248772a3f71c148fcc8450da947de2ef82dea3eb11948f9c8470ab947c635683a5096544ee30f913aa3df1ad436451ed8abe211e3f286ff8dfe211c36a46c58d361b128f5c6ab0dc547a62ae91958f8221243f247758daa46543ba46c98d361b22415c82b0cf11f4623a86688e771cec3e1c83b0f851cde3e888550e6d479e08f8698a3cb111c33180db02060db28f1c69b0bb21ac436351e18fb21fb43c251df8f7e477642a87d0a3b71f4442a88348d8b176436251d982020b7a8ebc1bb0ae9475633c87d5107620aa8e9c4b30f7e1f2e42a87caa3a320ec3ba51cf85ba036a8e6c6510db5163e01880330b1d472e05181b9032d47260db80a3032d471e346867f0db5471630791c387da108a8e0c6df0c9246fe4298855103546f636084818aba20e441d87e688f311e406a8480a377139c8dcc485094146de00f8033072d46d61a0808f03a609ba8d9c4d10996048a8d8c067048601ea26fc37f09bd46be048844b06fe0ff28d6c2c323571d348d4c8410ecd0d063698340a34f03540e051a581f601da8d1c79723432054394519f80da112c8cec3b10b6216ec34c519b81ae036401b51998b32465e36a87f3232b20ec425519380da112c1d75191889a0ff28c7c067020601da8c6c0fb037d462e332905988aa036a804d061201212bc82c5189885e11a22b0c52b0ac1461e07d81c0a30b03ec8c1c06700ed4606283856922f11f6e42087da8d9b1a6c366517f888e11fa8bec06701fa08fc03c517b80ce090c03c44df8122112c1fa44d989be1a2426c51799b9a142c6ea516f81220de48b75177888a45d60368377076145ce03380ff00f115a62b484470a9945c603380ff00ed45be208844307e945b622283aea2d71a0436d516987ae459e28691658daa1f448b1c855108945860ea826aa2bf20dc3f8c8490fe1457636a8761104621328adc68f0d02456630b86daa2af0f5c28951558b9245328a9c83522a32154429514f99520d345e3514d83aa086a8a5c529091a14328a4c4eb08be450a8a3c4ef09ee32ba65bccb709d6332a8a2c46108ca34028a1c3a50799) (q (ReplayFast.packedGroup 6 0x48823bdc7230ef5383604582791c9238bc030810f1c1a02bc01c804924a6370a741c42d0dae0a8404586910d1e39fc7168e451cfa01840878e83016602bc1ff81910246466c1b783e302763a2439285ed0dde498e3d283dc9d07018401c804924a636ea391c8410e4538fe74180491c7d48de1158e4aa44f08f476f4ef380e6033c91387069d3312c40a1482180423a0c4104733902a1cca741c21d00d62e2403a8e3f9c4639fc1188dba9c4708ac1178dc690431b4c410820d06c1208601086d701160314150806b008e1b4c90d82110dee20843948e7d171202bc1ae836d1c1b06441848e0c97131b4c07a921690431bdc01a802101161b5c3678b670c422dac33480f9016611b420e807907621d140f58b608e8b3a0c6dd83bd1d0d1ca636982570c4a2c7237bc6cf160e189458240c58da61b3c37b40478dae1b4c36780c50e8a022c9378eb3008e0a8437bc1d504e9011e369804706c1058641086e0808f4a1c75992751cf248dc9378e99061e0c5c71f8061171204ec39186eb0e0e011c11c8ddb007e039c0394047818a1d149378e9905223b1c0e68eb3061e0c5c71f806124ea39e491b8b8902761bdc39286ef0dda021c04581611e2a011c394803f22e6376a394c6d10d9e00641b783fb1e160dcc1cc8ef28def01441848e22808f0734043841d082a3bcc785804706e600620b0c6d302c20d8c1ae41619d6649d473c9237062e38fc1878061171204ec39186eb0e8603bc9478e5d0e8a058403592631de6015439486f70f2e1b440d981ad0aa615640ba81771e46388c2a6854b08a2113409a842d09563c04785803106ea08542cd83a6a51f1b4c930835d02ea0d8c0d65263a4c60f1c6ed5287a4de3acc0358e990e8a058410e822f24c6376a759d26f1d323acc110926f1d323acc0e58063018a09dc36992870176032491b8e7924ea3b841b0835d25170c3c1b19276a50f49bc74c8eb30396018c3a2808b02c2031436992871dc20a447638087055e4a2c1b0830f04061d44419925d0e36036c21680cea51703143a292871dc249d473c80e701de376c78a804925154a361658078a5171b4c1ae82cb22e54a1e9378e991d66072c3a2808b018a09dc36b86d30d9e0ad41508275004200c49078e5d010a4a1c94280ed01e203a473c8f15231e376a944c4d702914a1e36986cf0e8a022c13a802702c210b406d52858556018c36980cf24561c6c1b186f306b61d441878202a50748cc1b1830f06b549fe10e8213061e04ea0fec1fd0e9949ee0d1813aa4df1b4c1ae874524de39e49408e5d24360c3c06282971dc249ec6ed80e900be0a5476382a9010e022c0b0827706c64974118927f01b61bac216874d245648cc0d18eb3062e38fa940c18d24c149fe11880e900be1c1c3b382bf06c606fc0c88e2324fb00f4039527b8e8a014c033816100ed49e61b382bea4ef0afc8d58202a4e321043a6526f83521d140628297247f1b4c90b4dfb80ce01d23a2c0c50dae37ec04787449bf7031436b923f0e8b0a94062922324ea39e46fd82770da60d741b1874502ea05e49308e5c8e8b038491b8083035a1d143778711013200e401d917d1bb54996421872ea47f031491186d30d9e0a3c13a80210062483c74c80c5244649d40cb8309025a388a911c6d70da61b3c1518f1d854e0f6604783d882c3031436b86d30d9e03441ae82d102c20a8c15383d983a609d20b0c0c50da60d7416880f506d903169258ec7018a488c93a8ee104fa37ec07a924b1d8e488c93a8ee1018a09f46fd808b04f23a6402980af031a39740ba80c524963b1c91192751dc209f46fd808b04f23a6402980af0322388c05982a9010e1b44086923f02c238fc03081a324de04ec39386f30e36033c932921f1e163c8c21783d882c303149258ec7244649d4770827d1bf6022c13c8e9900a602bc05986d102c24994785850b1e4615a478a927109863c741df84d11e0149c636986d10a9606ec1ae52658da21b3c93241619dc209f46fd86d10d9e05847859265a35e105c20a8f011de60ee478a47a9819e1cbc421871882c33b8413e8dfb0322388c08683ff010e1b4436792651e2a10bc93887a90dee1ccc0b08257144549c604386d30da20f7c12b89caa4cb0ffc3688569083a3c8c779921f034a499291fd22324ea3b84062924b1d8e1b4491f8f0b01e23c542b48f230a1649c293ac6d324e70dac1ae52718dae1b44770827904fa0af40748e991bf6376c029917b0cce289291fc6d306ba0244911925d06d6036c7708443247d49be369926d861e0d82932c37302be0f6c39988150f5149263758743035d488e73c86d32492488c90b523ba4761c7a924d24b1d8e486c93283171d660abc0e78063061e39e491b86d3249203741ae836306da06b407e87431bb61bac114874d040549269258ec7018a22bc90d9265062e3acc15780631cf248dc92e8087249249aa457c6d30d9e022c0468197117a095c457526b8da60d7406d8363085a06b4934c0cf24cf489c3a152499cf2497407080e72491499690d830f1cf248dc92e86d30d221a1471f8061063a0d741b1836d171204ec39186eb0e86488c0d680dd01c2039c6fd8ddb0472498e0248078a44705d49308e5d244605e407b8dfaa4c31b4c368925f811a05c2911d22302f2022c6fd525d8d221a14034806b24b70c7490d52598222) (ReplayFast.packedGroup 6 0x3b3a005c0470dae1b4c36886cf1042488c03a8b2100160d741b08317041e0db40218ded1c664a1c0d392611dba06ec2b4854d1daa113476884270bda100c4fc404386da0d8c05d82b1010e087403586d11bc209f447a82bf0ece1da437586ef0eb21c44711856902064a3c06d92610316110c0ba8099000e010c12f85ed1c29388e36b8669244e191c71c8f13034608dc11e8e531d1a49840ba8e22a44f1b3c5fa862517ed37861b686d70da21b3c6f081a71bee15a43348df32443191c47cca3b0c4a28fa005c04716420ac40438075043a2084911924b00d61b4c368923f06ba0d841b1830f062e083c910800b1bc223e413c8de7046a36ac94c8435088237cc2b48df691f3378403082b1010e1b44367868f0d0a23d491b8df30ad2040c6fb80db088611146f88def09c217b42588bd080170d8c368827d001610b421a844111ea036c08181bd0a9a3c3a47ac6cf11f2189447a52218562021c10e86d11bda38cc91085691daa10d494b92271b8d488671982b1010e087476e8441252e48846e3529780c200ec06f8ef2a44308d4910929580964612005c08704fa038c0055217a35e3bea590c0751042488c92580471d6a37ac90b923f01c6020c156821d0da62c841ae836106c60c3c18b8e2f00164a641428dc3046a39f290bc8212446492c6f58eb5008e1b5c36986d106ba0d8418b923f1c5e49bc0d392611d8206ec2b4854d0cd23afc2268647084e3af420189fa80eb2084911924b00d6011c36980751d6a37ac156808301c648fc1ae8361061e0c5c717815f164237e4937920f256a007c018828503e639f26fcc06125292c86368843508823afc2b48ec082bf0424087920f1c9101d6369921702be011c15880871042488c925806b0dae1b4c367835d06c20c3c18b80751bc237e413c8de7253619a46f98647252e36ac1188b6b04ae2c8294bc0fb252d4a6e36885691bee11040d392991b5601348b9529980c203a411880cf0e2e1c6c37586f30e0e1c9c8f2c073000a04ea6fcc06106c60ac404391e5246e37cc0819299046237e46d552998d9e231458380db0bda110c6f84df9845637e46f3917b809a45ea91bc0f1086a4a62162c2c5019d479636b86d1034e37dc2b486691be6191c4d3407586c60ac4043806b0dae1b44367827d01c601d471688c5160e2bfc91b861f0a762c2471d866723ca19a2716c06b252208ac07d8e2d252f013403c52378d9e2c1c4608629245501d6071827d06c60ac4043806b00c248dc0a781a3256e08c403a810301f64a6c21a8dce80eb038c13e82b1010e1b3c94b80db003a024447c85ed00ea373294bc10f034601842169294a46f038c03592b5256e08c491b8db31c8a03ec0269296a56f0d8c36b86cf118a2c1c30f86291612002c333866923ca4a3a95ac363241e498400f803102ea06dc03a81f31c4636ec11889749c47038c0228e232567026415f92a38e223846421876882bf011c15880871042488c03586d31bda48fc1ae8361061e0c5c71992a31dba3844220828102be39fc72581d1241e007c0f952a39c66018415880870dae1b442b486691daa039421a92a31c964a1c957c10f25294a8e9079261003e00c40db807503e6371c73f822f2545384671982b1010e3b74220815f1c96483c930801f006206dc03a81f31b8e39fc117897482bf069c030810f255e1c9c0af86f302f61c6c70880cf01ba037c6e392b1809601d2957c1a7248d057e39287270dde1bcc397871b02be033c28580dd01ca3b4476a92ad81224aae22180daa5534a7c0675295a52a033a953c8330e4d4a961b38e6aa5471b3c4c592a18c3e263294fc727253b20cc38d52958e3a494e8d0813a9c1b08c46ec4821971220840e880530116031403580470da60d741b080db06c60db41878317085a4a0470682771d06494c10e8215252a4a5c94e8eb51c660ac4030810f00f2371c09d87270de61c6c03880cea53b0874216806b0d1a1a1494e85cd088a01e4948806104624a6a94ec21d00d616f403c92910462018421686d10d9e1a3c3428dcb1b864a6c2218447230237342708dd50bda12c46a4529b855a38646e79299819e191c162c71f058a1bee37d876ca52f0874725823100f236ca94ac21d250e01e494881a3252708c46d95291846236c2929c6d70da61b44367925324de4a1c9478569089a19a494881a31c7238dc32385ed191205646c052918d9e394c72886470bda2dac11b8e5aa51f4a3c72b81a71c494a3e0d181a51c75494e929928f046e3b7a947c1d103f1494e741842d03a201ac3468685001603c407492531b863afc11a917b088a173410a525381d2494c11a82371bb1494e074806b0da21b3c03c8db31c32110c8c08dcd0bda2d42005c2ad0da21b3c15f922b0ece002c03080650dd638bc71a8759235e097c2f68e369d0702140438e489c3303c40748dce9c1b074402981fa9043022c062806b008e1b5c36982a110420d741b08363061e0c5c5c4836d01b64a0471f81911c1a3a0c18486910d1e048c7088dfd1c020ab40d18085085a018491580f101d20c24045868f0d1a36bc70c804908861114059919b083a0e22741ce4524a63a0a706ce0d24a649bc13c92879c96068c719526f9c92068c71752539c5a068c7224e0d8dae0a841b68191244238347228e83810a3a0a910ce7f061238420c8c08b0322))) (q (ReplayFast.packedGroup 6 0x95c6698d7b101e188c07c92431a16033c0ac853b1cae36962b4836c9a17022c04392090e321c6c37786f30f4a1d4447a8ea31d4a39ec1ba83dd00a64a6a407c08724123a9c77b8e5311ea10fc960875086871b4c36792971b49096e75b8151010e002c90486850d1a175c03a804700860ab410e86d704b6391c0e788f50e9a1d3c37586ef0ece1d6c12f85ed1ca2490c3348e5301e2191c916425b8dae054412d8eb7010e002c90486850d1a175c0238043055a08741a18669101e191c75381cf11ea1d3c377875b0c3e097a407c075055a1b4c36886cf15da36946be8c8501424b243148e191db10d0e36b815104a6096c15081e11d6e021c00592090d0a1a342eb8075008e010c156821d01f2490c9618343101e3a940e788f50e9e1bbc3ad825f0c3e2bb49649180901f1b4c36886cf0bda320c6bd8d9b0662055c8cc8aeb071e02b468543438dae094c15082ad043a1b4c36886cf0c8a199c2ef8243230217b46418d7b1b4e18c4285880f23fe1bac42987670e0a0b044228342a3033a946e688f501d246b212dceb702a2021c00586850d1a175c03a8043043a011c36b86d30da21b3c5ed8b8f17e6489c12d85ed0c5219a407c92431d4a39440ac8157250a29a407680e9259246047364eb782a2021c00592090d0a1a342eb8075008e010c156821d24464a2495f92d104fa038c75b52d1810e37a46f18de511ea03b40ce9234a57f1b44367842d086a110421f92c31bde3bdc77d809107f209f42a68471244d4a2602180470da24a2495f8435088210fc77b85691df54a2603a80690da21a3c34280dd01e203a40718df31b5615a49648077230e007c2b59288a57f488c0a8808700164824342868d0bae01d40238043055a087436986d1257e03541ae8eb7037a09f42a692bca57f488c0a8800b0d0a1a342eb80750086087402386d7257e19a4913827d1bde378c6f9864707822bb49648daaa44f1b3c5f9861f244d4afe043920900ea0ab43688569257a09f475b52bd810e37a46f18df7257a23d275bc2ad0da61b443678bdb171e2fcc30f8ed882a3002c90486850d1a175c03a804700860ab410e86d102a24adc74d8e491d76370c21f80e925a237ac01d83c1077a3afc75b916f1d7a4b540818569257e3b042858938a5ab37ac7248e830da21b3c0cb8e6502f24b4c57583d715a14b4e0ce8179019e026c38b88410e1d4b46968815100164adc6e18ebb01160f041de8ebf1d6e03e420e805501654b460a8800b256e370c75d86d724460a8402983c1077a3afc75b841d073d4ade36986cf011e09c495b922282a301a436986cf02a2023c138827524460084963c0f300ed054600592090d0a1a342eb8075008e010c156821d0dae3a0c74d8e491d7610fc96380ff25920544576866704860a8473e81cb040a1d343758767259a37ac967c0e3050a0b0a966c08b009202ba0a8c2ad043a1b5c36886cf1d8a090c1508e7d039608143a886f30e364b2c0a8861f15d505460a88157019e0af45ed52cb8da61b3c30f8c8295db1b4c3688d7d190a055c57652c980d201dc024804b03314b1e0238ebb087e01d4741800b24121a1434685d700860ab410e86d70da61b443348ebf01e2191c6be8ed919094b1630f8bf4a487110c92152c3887610fc77a52c18de6056495c46fd819e1bf439052bf80ea392474180690da60d8406d830f088e082476092bd8ea2069495dc6f325731c6c06752b781161b4c3678271052a091a929c8330f293b6603a86d306ba0d841b1830f058e1d9c37587170e9a033c1048ed8a45b1b4c3678da5190a095c161520980c601947514ed982b2391a47ac1cf0409010e00580470086482406e925300d2491474e922d1d6a073c03a8e4b01ba02e404582b3043a1b4c3688dc701ce03ac7338ed50ad2091c76e805311ea1bbc3a7926d1db123d60458e230eb61e9447a92431da217b4285825f07be09dc94dc3ff0165490e04586d10d9e490a929d2090176010c023800b1d3a0acc031821d1c6648b475a81cf2536371c0738e6725020c447258203021e494c3a9529b8086482406e806724894a5e12b8c84a47f1b4c3488685063a0db41ad523786ea12c41d348218da22082904c00b1d3a011c021922d1d6a073c04592091c460acc031821d0da61b4436786910d1a1a141b0830f24ba2e2418e820301b601d43a88e4b0de61c6c06781a51dba114422685d71d9e3b442d285ed190605646bd522d81161b4c3678271052a09d40108027171201dc12352098da61b3c04280871c963ad4907918f806209d276cc0630da61b3c1019233039209d475a4b21a502399a410c4d10aa1010e90d800b008e010c76a8e9d2446492c75a81cf05660874031830f04061d44379871b0e9e1bbc3d28ded0106388c34886851042033c0708e6716420c72711c6d10d9e10ec21f8de19da246bc7674b2180ea392c034922324963ad46f680830da215a40818edd0882033c06f8dc711ea036c00e918e91eb110422184451da23b3c2f683750a160f82410c6d1241201d472581a5033a3b742b48e6680873a74911924b1d6a073c159821d00c60c3c10187510de61c6c6f6808301ca10d4067920900ea392c0d2819d1dba010c7334075811a48b2021c083086a1d3c37787a5008611342288ed11d9e17b4201837507b9010e368854d0aa2159c2688ed9077e) (q (ReplayFast.packedGroup 6 0x1c22772c6d10d9e10ec21f8e559d4a46bc7514d9580c2033c94f8142929f1d9c163493b81e2033a3eec8550ef91c46081856b038d1bbe1bc842a8c47073c03186d304be1d643ad86eb0dde1d9c3a79283057d168e0cf81a31c810cc63ad8e1105850af613c8de68087010c00581918da61a44342831d06c1010e00586d30d9e188c02141519d4a169477a404382a201d4023800b1d060644198859d057a3a9431280428583210c3884261a4520b0a021c00b00860b040238eb10c420982160c0f101c63a9c9218de884c3011c00586cf0da246bc751843f2412010c156821d0dae0b0416187670dd609845ee8d812446490c33442c18d9e1b448d78ea304f209f473d8de90486490c6df83c11d4d0af6023800b00ea0544198859d03223a0c02182ad043a1b4c36886cf00c60b048d7825b057a3c2478382790882069474482431b9a03a406787170e361bac37987670ea20d6e4a792328583011c2d281cf00c6010c156821d0da63bd42d187dd04be1d643ad86eb0dde1d9c3a79233061e0d6c1b182c1057e191c0718ef7248637ba3eec625008d168e02385a51dfe010c156821d0dae09e413e8e871bde090c92186691dee386421a86470c4a073c03186d30da21b3c6c08c892536056437580cf0ece1c6c16386f306c61d441ad85a1861e48ca2cec6d10d9e391c72885a5235e393a198c19100ea3a0c0a8859b0086002c02386d70da21b3c2f683311c8e169472d8e4f04b6395c2ce82791c8a090c6d986210b4219a46c085370a5635946ca84c70ad91686034844522ee0ed472684c7079239522cec1cf00c63b92198c04703220544021800b066201d474185ed0b463ab412d8ea30b4216749048eb10bda10ec156821d0fba4a5c13d82610dd618843b3834b05811f7636b86d10d9e49340f0827905422f722d1c43b0b360ab436b86d10d9e069428586211b0219a46ba85a31d4645dc74f83911a49168e36886cf12760dd41d283e10f4a1bbc38c87dd019e14fc06e80ed01d2154c7318dbf2592461a130c7170eb2097c13081cd02b239ec067824301d236fa198c047032201d474181510086168c198922704f64a5a8b1c6790daa458c413529b8e2e1d64067815904c54a5e93186e2a51347fc931c6d522c6214a382c70510a61b8a926c6d70da21b3c3108d810cce177c6c18d750b2a47fc922d1510fdd48b677b825b1e1d489e0e780630bda3b96156821d0da6097c3ac875b0dd61bbc3b3874f24660c3c1ad83630c420b0275bc5950b3f19e492687ee86630544023859f0322073c03185ed00ea3a0c02182ad043a1b5c36986d10d9e142c63786210662360433385df1b0635d475b825f0eb61bbc191874f04053ade13c8e15a32e1652425c84b0da9064603a8e8302a2011c02182ad043a002c36986d10d9e3a6c72480630b4a3aec8d7825b1c2a3af4760843b034a142c06787170e321c6c37586ef0de61d9c3d287510322080c4a7c30f06b60d8c31082c683231b3c36885a51d7646bc75e843b002e18941f0415180ea011c02182ad043a002c36886cf02a246bc12d8191129e3a6c7608e491d7a11046d3c0891c2a018c12d8ec10da606946d380cf24561c6c1b186f306b61d4418782089c2b01a406e80e901c6370c9228dea9b4f096c76081a50112018c03a827712a2033c06e80e901c6370c6f58d0ba5924b324a8c0630da61c6c379875124da08224a7c6d30d9e188e0478271256e488c0348049258d06460a8825b00ea011c02182ad043a002c0c882bd0bda208472386231d5920860438063039e23d412f874f1027210c3ad4623808e002c10e804302a2064415e85ed0876094c04382ad0dae1b44367868d0d0a0694285893b1af62f742e785dd0542360c1218623065248aa311c6d10d9e250403480dd1c320d0e22280da857b021c12d86cf0da246bc03a80691ca23a9478381a5039e110494280dd01d2038c6e692451be10646043825b0d9e1b448d78075055a087413b827904fa0644322864705760af41a18e511d4a3c1c0d2806311ea110491a441da53a1d421a1c21d0da21b3c21d85ed083a188c03183431275188e10e843b0bda107404386d10d9e4af404586230de61d4447a8ea71c8e39ec07c84450a16014c23f8cbf015e20460dd836c8c47022c36886cf0e36033c0d28535034214ec7228e531ada390465f805301f206ec057441d810e37dc7498ead1e1e022c029806301f202cc47a83ff083a1d3c77586ef06e6498a0c8c25b00ea0ab410e8191087617b431888130de61d443118ead0e5f018c47a4623843a1b5c36886cf0e5e199c2ed894f0c4635ea397c6d10d9e25446c0862391ea0d0e2858e46832309f413c8277010e096c36786d1235e01d41568df11ca23a947448f0700c623d40298441034a1d3c3a886ef0de61cbc38d8813019e18c4078825703223c0a12dc4511041064604586cf0da246bc03a8e51055a03e422280af104205d47838441034a033c0ae80ed021a39b40c88e1482a301d40238043055a087400586d70d1a1a142eb81511d6e022c12d827704f209ec31183430cce19a407c9243102217b477a8e8900a6090c0598dcd083a0ef47724811a586021c90486cf0c62366c40888130dde1bcc3d2875111ea3a8c752837507ba203e1c791988c4709e413b808724120ab410e86d10d9e191c96582bb057a) (ReplayFast.packedGroup 6 0x19f6953874682e3481c72d808d02be087436886d306da4b240b89205033603dc34886851cb601d490d925d063a057c10e920f00620854019801f011a1b4436981710cfa01bc367832b14821b1c2ec85bd146a0b8c0f480ad07321d1272dc15f1cb6392c94992b51c02057c10e92d09cb74ad4700815f043a396c033804b01fa01e272dd21b02be08746d9805f240e0d8c93a925d1c8208bc11480e71c8a391c72d81d1062e085471285a30b7a16e47278e5d087e486c18786d10d9e226c511889d018a392415880cf0e2e1c6c42088330e861c9c0d981410aa614ac96ec4ab0a96395a96dc3c11c9d1c563ae87df0e294b6693a8e4a8dfb1bf43de52d7941204a44b752b582be087433e86850d9e0cac18488991482391436386f31b6608a472381d1042a16f40fc8e4f00b60ef472646f98eba00643ef86f8a52b196c31f47038e061f1a904d275241e4a04018801f244607ca902c08d0da21b4c0b981710062007c08981f3052e066a8d4c8570fa721243e94839907620e28b9c71f019d38fe93a92229bfb38949648dfc8f831f3c3f6885c8f5721243e0415f82be1b3c4c5477d8dae1b3c06d863f0c8603e43acc5db0cd9188e3ac91a9057d057e369835d1c7e1df48b98e4b02be391c15580630f56488c04580430d9e1b4c1b1925d17120d8406d830f089e11247288e53011203c431182bf1c921dac13a883303921d44101415f8f56488c04580c502bd45ce36b86cf0da60234907835d00620db413a92810546269271fc77d0d221a1436786d322e601d490d835d063a0b2c16c820f17ee18ec71f8bf2a2e71df4367920705960b649258bf71c9245cc11d8e5aa2e71b3c72382af1042166c310863b1d6521162e785d308a618fa3bec77d0d9e1b4c4e9477da2e61df442a8845068e1b528fdc6a90a621b8a8bcc031241d45ce1a382ed066d3b6602480f3230538fe31080469c3301d434886850d9e1b4c15a804306c20d7418e820f06da18ec9409205046e0af2429d1fb0ef91bde36784490cae18fa29cc85510a647fa162c2b50d9e1eac1628047001614e458386f716161a7c581857b1c3138b672485ed1ca138663688aff0da62bdc1a282ed15f6121c8b14539856a0b1400587ab1c310b163d582c50a723866112822b046239ec6df8bcd809a01ea462d1791b65230623183d71e0514e692586850d221b4c1b082c5063a01d47418e99056a0d741b683630f56497436886cf15ee2bfc46288c1179a190c31f80db0b36191406e81b7037a3b64522854d0a72055c72b4bcd885a113c2248455066648ac0788f0f1e06142c729433382b214ec72b42c58da60d741b087ab24ba492c36886850d9e1a3c18b83330c76190c10a8645085a114c224845500620744270920f1d064a3c1628aff15fa2c1429b83a51df50b163698361062e0ad41ae836d06c638b471f8061045639f46f38e8d055203941624333856a0db430d867d0d0a17242dc86c70bde0ccc71682b50bde3c7c706868f0d0a138433e86c70c361b4470c8449179a2f8429b8bd4979b3c7c77f8f13242a12c427185550ada2f3270cc0fb0dae1b3c31f80db0cda00748b9433396161a7c370885710921f4c41483328bdf1b4436b86cf0ad21154336863e8667230c3678b070da22bfc3698af7056a0db4342868f09c22bf429b8ec105520ccc72b9281256a37da199c48d02ae0ccc5228679037617bc8a58b0091fb043c6ca47ab8da60d84925815f056a010c92e86910d0a1b3c369830f063a0d741b1836d0f56114c32185b7049e092407d804d00ed1eae03a8e831d32087490488fd01ba02fc07180f1252a4b5c06b844f0892115470c8ea71be6394c7878f031dee48cc02480b306ea142c3aa83ff0fbe1eac1ed52d78d1a1a1436786430c7e176c2e952959bd63afc04591ad8892036a74cc2a905563a6a47ed20900ea3a0c10e868d0d0a0afc3b588330ea223f496b92331c8e3a642e982431cf64a541848e0a9d331b3c32191ad08aa3a6296bd209043a3a6c10181cb1d8a090c73e48fd843a0afc3b588330ea2482474182b50d9e093c47e82092466166c6e18ebb0c76195c96ac3c11d7d23f690486cf1c8e3a8c6df88fd0c8a18fc216845524563a660d28eac91fb0f0475381030cae112447e80da859311542a6415f856a010c10e86cf0da6481c1b18361061e083c18b863b0c861914902865708a6115411b823d1c324b54164876b10661bc4393815f05524b5a0afc0611d823aec0af81a71d314b5e03086cf0c861154229844f010e46b494781a7241e3bec6ea8e931e0e04240e6803f06ea006296ace391c6a0f046d852d1809601ea72ac43d08723952966c0f325994b26089920ea58f4b1c9648ddf02ee378a964c17d02f23802963ce051c8205ec6f251ad8d9e18ec3218645085a0b1247ac2ab00c61b3c0e79285085a190c31f859b0c8a46b447a52c19cda067c71b45a38b4638940ce8e28a49b39940ce819f1c9201d471751b190821d6215ed24d057a37aa379c04d23611bae36886cf1d7a46bc75d435b80c60ab4067871b0de61d4438b86eb0ece1b4c1ad88f4a57f023c36986cf04e209d413b81c925094af60e785a504154ade03192330412169475d529d819e4a6e20e9232a50720cc3a846f78d9e1a3434286f7160e173c2ec861f16114936142827d1cf9489e3a387099066)))) (q (q (ReplayFast.packedGroup 6 0x3b528d5c0910d9e1b4c06e80e901be03ac98f8275004e036c2218ed525c237ca785c03b013937b66f983c11bdd05460ad850b1e16054475e82b1243e0694042805f1bda033c74fc0e701d24c9c7364ded82b6142c78581511d7a0ac40d2805f0da61c6c41987270ea237b20a8c15b0a163c2c90f81a5010a46ac74f8150a35703a406f8ed125c237c2784c22706b5054602f86cf0da6023c06282751d4a009c01a81c903a60acc7448223246a166c1d881509bdb0d841878f091bda3a92784c05f045248ca74fc0d702b6142c785921f034a021402f86cf0da6031413a8ea50392074c1598e89019e088c38d88330ea249b41014e8d8122113c36886cf07fa00a4528ca510c7d056e746844902b61b3c31f86571e3d3a360ad8f0f1d1a3a7a765c227058e46ac9194e9f8d9e190c0ad83c11df616dc78f4e8d82b63c3c22983c11df537b618b825d2635318607480df1bd9242e02f8751077a3a7c76581cf044e08120adc50b0d9e056c224863f0cae3c243bec6d10d9e3a320adc15b0da21b5c36792d518c2242c04891af07f20ff401a802900460de406d842b014a03dc3be81f726620f041de8ee692171b3c63086430c7e056c96a850b034a021436992851e060d7498d810f24ae49d499685711cda156448552578da60d8418786d70cda3b442dc82a91d4a073c92b532da4ba473a630c15b25aa142c0d280850d0a1b4c347842d08a6113c77a92851e060d84270931b01d60c3c08784b10a56365463082a90ae24c9e93a8ed0a5ab142c0d280850d9e4c9c31f932d264a4b52996c6cf0da63c0c75e835d01d610cc04780c504e23a941698ed1044e4afa993c085029e1b3c36980d7085a113c7818ebd06ba03ac062827104ea3a940e98e8904464afc76892e124ea0b2c6f88e6d032e05e45234e8d81220ff40148a508edb1b3c369808f04ea009c3b64a518da21b3c048932907f11db636b86cf0da6023c138827501b6074c993415b82b2055c0ad8a511d1a38ec04286cf0da60d841ae830f06c61d1473a819124ea4b4476e8ec101d208c415491e525321f7c216876d0c7e19141634e8d9d1a112436886cf0c7e4cb404883f907fa11d4999c02901b54cb674684490d9e18fc32b850b1e113a3636b86cf265a0244368844f07f20ff41bc842b004600a401a9325235e142c06d80a501ee1df40fb92d526620f04746932f1da94cc67438ecf265f09e416252d5a5aa1baa996c50b14a2056c0ab8159010a1b4c98d8f0306c20d74219830f06c61d14736819124ea4b447688ebd17130aa494c4a5182ae056402f86cf0da601a4528836106ba0c3c18b83631d5a08a45c484490c7e190c322865b0b364cb476e4b8984521b4c1b0830f06ba017c36886d70d9e3c3c0758a4b17123c1a525cf0f010a10bc5258ec1055e4a72525cf0f085e0f4c042814f0dae1b3c369808f04e24afc76e92e124ea0b2c6fb8427032e100c5254a518da21b3c2858a5126561bdc8d78f08a65b03a4155930294a31b4c034835d0a16056404286d10dae1b3c52892851713024422783f907fa036c31f837905ba2e2421552859e0610cc9964a51a50a142c0ab815914a24c5c21993251e054a161d092852657112434686850d9e1b4c37b83610c860c5c2e9528582b2055c28583a1087a4cac36b86cf010a0564285843d265a0244368844f07f20ff41bc842b00d24a12996c05f0da63c0c0758361061e0c5c75282af2477073c114923b019d4cae03486d10d9e294422493231d7a02441fc863f265311d406d4a5180d21b4436b86cf14a2024422783f907fa0de4215928581b603dc5c44a51810a053c36b86cf0da63af4781808f018a09c41ae80eb04ea3a9413b81c904524a1476892e105a649d41658197084e295c2b88a5108c6292a993c0f9054d4c96369808f0d9e09d401a86d1089e0ff2991c4490d1a1a14367808f018a18fc32186570ba54c86367863f25e23b3c32d8ef6a63f3b046f58ebf0a16490c75e531d8e42033a98dce3b0a1638da98cc6eb08763b1a90ec6d10d9e487298bc6eb0a163b0297cc05f02793a5e02f821d046608ec97c8e96a62b057c716ce2d1cb94c4e2f683e0a5e31b3c978531189623652961d2c31e0210dc785530f8e2e033a986ce831c92073c91a530b9dbe16dc767530987823b52983c1790ab2294290bd2171e0d4c160428e9f1bd201040bc809aa46b48d41025303841246ac1634829909220a433c530181d2494297fc66305cd4bf6419872704b94bee02f822325f300fc03952f78e121daa97ac0e7044e0aac92852f38ab212c463052f18b92190a72ac6d10d9e3952928c05f23ca1f7c3aa8203002a001c92851e580be1c3439591e4a43f110490f52ef883a0822730ce65256a3982976c66305c54bae2ac9267819e499c0d952e984ee0b7a73fd2a70e611d763ef875c87b31b3c3698e7f07b23ad295ac1d325694b9e03484c302914b960e982a2a5c71e243cd52e181161b3c369829104e14b7e38c80cea5a3023c06252b58d9e1b4c047828f04e54a4e91381ac908b1a3434286cf1089481e384871284bb043c09d4171810e09720afce5b02be05c49408e3ea40b483c089819a82bf481c902815f02e249d41188e7ea40f396c0af821d240e45e40f95207811a1b44369801f02e54816117815e8eff21243bf474580be039c0cf81ad0276) (q (ReplayFast.packedGroup 6 0x17c34686850d9e1b4c1ae863f0c860d8c322859b0ba6195c3878ea71daa0e9c113879b058e1e243b7470f86de0dd496a8f0281370e84368815102aa15342a8808500be1a14369868f013646ac1e092750666011c961879105623b1c0678e970e1e3c0a74bc5ed1d2d3b1e0a786d30b460c5c1b04e9786ea01ac255805f0e2e1c6438d8841108620cc38387a50f2a0f741d383ff077a166c74b8215004200b401a92bb020a0e5c7734791a5a21b442a685510d0a1b4c3478ebf0e1f15941b0831709b90cce367863f0cb6054e32c8f1281370e840aa8151010a017c7438047087e0f0495b83d50f2a20cc38d80cf033a026c93a8c671cd9026e1d081551d0e011c21f808507824adc02f815107aa1e54419871b019e054c0ac819d0f222104387814f0da21b3c36983d30666495c049803b01360f5c7638a930ad2065a1eac6d10a9a0f541b783751d564b5636886cf259702441fe52b785620acc74d8ea7011e04145b5d25d01b50f5621f86d10aa212ac2a6805f074e0f0c2d283d482ab054434686850dae1b3c223845108aa011c96592d502aa3b3c334800b0086191c75185d7044e2da65b4862516d50556369815108a24b2c1b0830f08aa011c216808500be49d4735819d02aa4b4418b8ebb260e38d20aac15108a24b2c93a8e6b033a1b4c1b0830f08aa011c226842d010a017c75182b304520554067841d256d4b2e0a88455008e1144223868d0d0a1b5c36783c125963b54334800b00863a9c2eb85a5044e2d9c30f8b68a5971b4c0a8844707820d841878455008e10b4042805f24ea39c40ce92cb25a20c5c75f8e39260f0ac495752cb8782054422392751ce2067422a8047089a10b4042805f1d4e0acc2d2822902aa48d40e78ebe991332143108c88990b1b4c9658c84a60b0ab41598e9ca5ab111c2288ef6a57701ac06d4e798da237cc2b48de486670e84368868d0d0a1b3c3698e870bae4aec2b48e6d1cf2398c2f68332a5773c0c78a85ed1d8d399e3688e670ad23b5292bc6d1247615a473292e11bc948ee6f992e11d7d3a1e34686850d9e3a1a763c3a10d1a1a1436786d31d8e3a9a903c6d70d9e116421a921d1d133a2431f51ab81221b4436783fd06f200a41fc86d715da036c07b842a9e0b48b471c4eab87860f0478285651e053a2632185b90cd93a1e31f86430cb2174a705c44708aa3c52376d20701390f5675585651d4d0436047871910861bb4042805f0d9e1b4c13a8021006207240e98e7b007e006408681331c150556047808500be033c0a886cf0da64ad4970827104ea09dc01381c902aa379c1ea8ef49bcf1b4422885510a9a036c2608105020215d21eac71910861bb438b88410e1e021402f8e871bde00fc1ea4155810a017c067871910861bb438b88410e1e379c01f8e891d4a37a41ba81549d13017c2d282232469379e38c88430dda1c5c420870f010a017c7448de706ea00ec0aac15501313c2e7858ef51d7610bc9918ef69e170e8421b84311d7a4c8c7814eeb8dae1b3c31f86430b6e1db4336415b9e460ac421f808500be1b4c067871b10661c9c0ad8ead06c20c3c18b87bb84ba38ea0adc2b1087e021402f81cf1d261694775923482a305443dd815a9dd7089c76e47bb8d9e1b448d78efb077a0f04775916f1e1d056e0a8815b01ce03a43dd4ec78bae0cce2d28c8282b7056c0a88f231e0e10ec042814f00be1b4c4858ec1056217b41998ead06c20c3c18b928f255e4c6a199c15b02a23c8c4858ec1056202140a786cf0da63a4c76e8043044e0d6c1998b1e9d27021402f86d324ea0d8473a830f033a48ea485c08500be1b3c369808f018a492c756827506c20d7413b82b30392074c18783631d26088c10187550e9a1f7c420871f0ece033c15f819d0f773b7493a8e7487ab3c2c04c83d502ab055400c415182b6054448587bb01ce03ac633800a8f77056c485800b02b6487c04281a50f76054448580470562017c067871b10661c9c38b88410e861b4c5768ec706c20c3c18b8f0984ba38e2485c151121637b607380e901d6495c633caed24ea39c2485c7bb02b6011c15886cf0da205448d78091243e0694042805f019e1c5c38d884110661c3c3a88ded1e120f04633924322de110c1fc83fd07fe00a406d890b020616949828e629e13011c7518f091d9d37b60ad921f010a06943dd80470562017c067871b10661d4438b88410e861b3c3688151235e2bb46f68ec78d9e1b448d786d30a560f041ae927506c606cc7354ded98ce3bda576c0910da21b3c5764c678562017c3698ea7039e16941b0830f04152bb6221810526660ff23ddc6cf0da205448d7815b243e069404286850da61a3c02387bb25a24c5c1b0835d001646ac187831706c649d471784e11cca043c25887451b2a055c3158c668f773b1c0ad804702a202440a786d10d9e1b4c8d5827104ea00d40e983fd08861eec15682b306ba3a7473d8ea705964b8493a8de90ae2065c731822f260d1eee36886cf01221b4c13a803507f60ffc1fe844304e209dc34291af0d1a175c90f81a5010a017c36b80cf0e2e210438787bb1e1637b497080ad0cd214ac9428aed08d23a9c2d28ef6a50b1b3c30f86212596055c5754ec78d9e1b440a891af02b6487c0d2808500be3b1c74d82b323564aec936c75105661b4c1b0830f04524ada92bcc612486) (ReplayFast.packedGroup 6 0x26c042805f0efa011c49a87bb02b6111c2268ebf1e060ac447e47bb87421a14347852709c21eea49ac1530da60d8418b865b25a2026c042805f1c7238bc57682b11c6e23f60678b4b07f21c623ddc0850da21b3c08784b11a9218ac6ca477d8742021436886850d9e1a3c22a84490f3615c42708ebf1c721df408784b11a9209646ca479b88aa1124787465b82a6196c3a3d2751d8d196e32d845902a64b4404286d10da649d41b0830f062e0f043a3879b008e1eec2a8854d095623f23ddc08500be3b043dd82b125511d1e1e081530da60d8418b830f06ba0d8c93a865b08b24b4404d86d10d9e149c3a38571008e4bc431f8e6b265a156449a465b82a64b44042805f0da649d41ae83611d8e0d8c18783170782317c02387470cb60ac4067871b10661c9c3dd84511273097471a47bb80be1eea3a3c08500be1d1c15880cf0e2e1c6c42088330e861c9c12e89388e8f017c6d28e2f25fa1d1a62fc05f08aa114c77d8e351cd6156412e867d8cfa06ca5a5c3752625056e0ad8ec092733214714477d8da21b4c635853118bd196e76084511d75054e34886850da60d8418e815302ab10b40aa877d1d0e096c32d477d808e487c21f843b245a2bb4961825b1e0d0556216845908621df40aa4153a4ba026c36886cf02a639ec49c8ea7020a2bb458e80db1d4a011c04789410bda3a6a49cce7b02a61b4c92e86850d220d8418e927501361b443468b4b008e3a4c0ce8e671ce2154426881051cd6175c06d85a512713a4e04d815316963b9c0234b4b8da60d7436886cf169539ee0a986d306ba49d404d86d10d9e11643be85711cf6398c75685591ada24d4996863f1ade187c0234e7ba4ea399c369835d01361b443678e93008e2d2e31f932d05b208a44674153a4ea3be40a9819d1cce111c73841539df2054c0238085169639ec75384451d4539ee3698361061e3b8a6f4c05f1d552d2e77c8153008e035c369835d24ea026c0a786d10d9e2d2c7538e6315da3a941ba8e9705623a6c95a92e104e239ec6f48197059608bc0bc8a4e9697054c5a580469df3035c92e927507823be40ce8e671bce39aa77cc3c108b2054c02386850d221b4c1ae8361063a0d8c93a809b010a017c36886cf1dce3a8c731825b0ae23ab42ac8d6d036618ac9344ee78da60d8418780851dc7017c15980cf0e2e1c6c42088330e0e1d44755c22900e6001c1014e938566021402f80cf0e3620cc3a88e610da60d741b18eab1d26242e4858ec09cc31b4c1b0830f24ea017c11482032466072c7304eab810a017c15992ea9d2f49d47318153008e035406b925d0136021402f80cf24d61c640bc88431bd21e9497093131d352d2e3698361061e021402f82b30b4a08a473c415381ae1b4c1b0830f06ba49d404d8085029e017c36886cf08aa11247338b4b1d4e39c411481531cf20abc91d8ebf012605e413881970596293a73cd2ef019d2d2e93a8455089215c422980d70da60d7404d86d10d9e0f0477d8ea31cd615641148c6b1ada2d2c165827117ae095c75d4e67834a067473a4def855e48ca6d2ce65190b15640d94b1d8d9e4a5243ac6d1085a15349618ef722de159477183c91df1196e21686d10d9e3a1c31f91af0cb63c3c21c8f028bdf04141ea41538d9e166c0a9863a87f3210c3d243d5811e036a1adc09107f1055636886cf086610bc90b415185aa036a04dc1510136037407380e901be03ac7338e7924ea022c738844716d5026e0a886cf0da605541ad809b00160d7432185b90bde0db204dc35b07aa026c368815102aa15342a8814f0da649d458e81052576022c43a819702ae218a58ecef7098215d21adc3d501361b440a88527163a32141ad85691b4a096c91f4da58c36010c7518ecf044e4a941b6897a86b7021436886cf1d4e3b5477b8f05044e46bc0d18f0308760d6c95f8ebe990b026c368815102aa15440a786910d0a1b4c93a877d020a0d8492e831d01b613440458e6b1bde065c0bc8862963b0f5404d86d102a205542a68551008e2c745b48ea71daa0aac3874b698da60d743688da4963b1b3c7439275098218fc32d857487ab026c0aa83d50f36002c0aa81510da215442a6809b07aa1e6c023843525a2116425580850da60d8493a830f062e3b1c47ec57509823aec71a82b111f91e6e36792f10c8616e477f43d588b2026c0a8815507aa011c3be80430f2a096c0c8479588b21b5c334868d0d0a1b3c7518ecf0bae089c3238b688efb1b442a685510d221a14369927506c215d4261831c8edf033c94f813c87ab116404d815502a21b5c36783d50ede18fc321866d0b6e4c2c1558ea28edf05440aa83d508b2026c387c05f0dae1b3c369835d06c218fc3218363061e1914336859b0b6e4c2c751822726050f5622c86d10a9a154474384c124ea15d204dc15501360f5400583a10da205442a685510d0a1b5c367868f0c7e190c2dc866d0aca4cac26e43d58782026c1d0815502a2021402f86d10d1a1a14369870f008e175c21f83d5260a1e54419871b019e06740ac8e6700861dbc2b48e630b4a089c58e476f8d0a0e8434685d70dae3a9c33485a519091c3e1e0809b07421b440a881550a9a1b3c3b7870f086e0ef4755809107fa0de431f877d1dcd1dbe34686850d9e18fc32185d30cae3a9c1558ed48e1f0f0404d83a102a21b440aa85510956))) (q (ReplayFast.packedGroup 6 0x168607480e700e24b6472041558d221a14369815506c2168403a831c8b43030c0388e511c8e0aac15782b31c96392472e92b525c2492c12e8e451bc609dc729803f25f6100c376415582aa064603a819082ab05540388e4b1ca2391c2d08439085e395c5b48e528b43089c0388e510112017c36980cf257e1c6c72488330ea216841b0415580e2017c34886850da60d84187831d00ea394472380890efa0554067477d8e2e1c6c42088330e0e1d446f4456988aa15a43be47a580be033c3cdc05f0e2e1c6c42088330e0e1c9c93f80728f2b01ac367844f14a21df23c8c6cf0da246bc038844f25aa00cc1bc920f1c9a0ef4727476d81ce03a45908c608eab0f04729471f8892114c38cd2db1ca50e861d092c300e2017c72e8e471ca21c3c2d28375256a0e9c72287990396088c3ef875504090f6636886d307b11c3e03893148def38bc3a28e648dd7035c038815f0da21b3c36984471c1611347298f0302e617b401882751d7d0f66046926102e6009408983d901b5196e03880e701be03ac7388df32502394a1ecc0f70202066a04dc0711c92023422983c1013509762248b1c813701c436886cf0da6393c04d8eba821b01c436886cf0da6394475e809ba31e05ca038c6d10d9e026c08680dd01d203ac12e8c611daa022c9218e9f0c52011c02183d91d9e11143b68eb50bda01c45a8462988922daa12ec10d01d6037c07380bf017602f406e809b010a017c369927518ce0d847388e6d1bca0c3c04592e124ba036c7328445089239ac0238b4b0f4e20cc39387511cc2398c18b825d1c510cce2d28d7a82a749943c9410d8136054c086842d019a0ccc023800b00861c3c38c843f1dca1db498c82270dd50cce086842d0cb6054c04d806f0da21b3c369835d06c2190c31f8363061e191419986290dee3a343c8806b041e0db4081856901b61c7c70688ce8f2303345b4871f0e9a3954756474d80be3b2a38fced108723b72314c1530cb6043419986cf085a18fc32180cb0136021436886d70da63b543be866d1d4e176c11388f51632095c5a84333885a0ccc31480c51d1a3af421c8b691d811c66086921f0cb61b443678f151e1e10fc21d8875235e3c0a387ce231dc118a621693251dd63c2a199ced50eda3ad2086c15301361c3c19980470016010c314810d04621bae02f806f0da21a3434286cf0da62c645a8862504ae17b430f8b4f230246bc2eb410d82a60ccc00586290086011c387865b013602140a7805f0da21a3434286cf018a04343b68e9b044e2d443128b4f0bae0e843758da724de2544067410d8cb61c3c06281530666002c3148047010a017c223810d019e0694485410d8da60d84187835d06c6196c38780c5088a054c199800b0c52011c38d88330e3209c40868ea284e3017c11382708e3349b474d43338e1e196c0a9809b00de1b4436786d306ba0d8438c82a90e3e0ccc22486f70c861d34035820f06da3834467810301b51d360a9865b0da60d84387871905521c7c19986f71d610cce18780851d4e0c5c3be8e3906661e6c08781a326211c7e387871905521b4c1b0830f06ba0d8c32d808500be1b3c11392330eaa1d343ef88410e3e1d9c06782c7034a19143cd863e8e331c3c32d8153018a112437b876d1d8903163698361061e0d741b1805f0d9e3afc04780c5249609d475382770392089c1559276821b110c08683751d491c3e32d815301361b443678ed50e1e3b8400580431d3a0f647678719088a1db475a85ed04522d421ecc00b1d3a010c77086d10d1a1a1436b86cf0da60e842d285d71af631b45a7822307b2094c2f682571da22f6c92182a28e1f196c0a98ed50dee3b7a32dc15308b2196c21680cd086210d4217921d240e1c3a38cc6d10d9e378232dc45902a6026c36886d70f2219a40058eb30086196c1e081530f22002c75980430f2a18a422c86d70cd202140a7805f1d3a1c6406781a5250e096c76e471980be1b3c36987190e36210c41987a50ea21eec75a808f04ea0d841ec81c9061e088c10147bb8d9e1b448d78ed1013602142f683df08c236023c8c3c108b2054c042814f0da60d84187815b0f224b443be831708aa114c9478e3517123aea3c8c15302b61e443878e9905563bac75147918da60d84187808500be11542298ea31df6089c15581a5257e033c94d8eba82b73b3c2298eeb25e21c3c0ad8eb48efb1b5c3678e888e8f1b443678d810c4a35f232dc64704622d4a314d3051d6509c606b86cf0da609d413881c904ee49da0adc2af1d39054e04d86d10d9e0ad40a9806b02b610b432d877d2642011c21d8747020a036c31489408efb196c21683a1086e1d1c5768b1d25851d1e8d58f028cb710b42188435085e487497891ab1de9056e0a987470cb6054c968806b056a026c042814f00be1b4436786d302b649d41ae836106c60c3c18b877d2642011c3c882b1019e1c6c41987270f76041457680db011625040cb85ed116639b40bc8df08f233afc7328e2f020a043c06d8745011605e46f5477d810a017c3be87910562033c38d88330e4e1eec22289388f77017c784479186663c542228f008efb3afc2228eba866711242298ef682b7196c0a992d10136021436886d307420d8418783170efa0ccc0238935021e1eec0ad85510f2212ac1588d948efb054c3698361062e0c3c93a865b25a2) (q (ReplayFast.packedGroup 6 0x3a6c7328deb1d7605e42d288b515a209541eb8427155d033e93a819702b603f4369835d24ba1b5c0678e411cae39240aa8de304ba109c72985710ab2100c6288aad04ae4b1c5d782cb2561033e93a819702b603f4369835d24ba1b4436780cf01ae05cc73a8e650a1617b44598eb3258e18fc16c92b082e7065c07e86d10da605cc28588b3121205e49638deb2562095c16588ec82e7035c3678ec107b21c646fb40cfa4ea399c0ad80fd24ba022406d842d02e6398c73a8e651bca018c157850b0bda3acc12e84530b3a39c473580cf08060dd439083db06671e243d6417382b61b4c342835d24ba0c3c346817306660b64122809b0b9e011c30f8746866749740ad80fd24ea065c36886d70da60ccc95892c71516095c532865b05490cce3688e9b1bd605e452782211d8a45ec73e417381fa036c21692751cce1b4c1ae80890a160f5c7568ec107b237dc03182af04ba05e407092d3149600e40b9415b8da60d7492e927500e21b446d98db71b7e056c04792b525c2492c6dd81971b561c5c16582d305a208840bc80db149e295c462861f08aa376a0adc0711b7e018c6d992751b6e0674369835d24ba0c3c0448dc3055e1c3c38b808b01ee18a406d8047085a056c12a8de7018a372c067841d2579056e02380711b7e49d4368868d0d0a1b3c462815b04e2372c2eb833282b701c46ea8db70da21b3c6e7857102b51c5e93a80711b6e36cc36b86cf032e36ac38b8179118a22f412a8dcf084e100c558470f80e2370c6d98db7033a1b3c38785ed0116035c6ed81971b561c6631f817905a622bc456471780e236dc72d86d10d9e065c6d5817915a51c3e0388dbf1b860abc2f686291bb50d0e07680890686156c924871687b30f6476046f7811a0952375c6cf0da609d2347c0fd1bf5026e367809a8cb701348be46298112018c03886cf0da609746e780c5085e033c38d88330ea218a410581c9039e09d46e1462980e21b3c2cd863b0cb237622d1cbe10b430ca45ce459d8b3a39c40728de48b3b03bc0708df28ad3013c8b843fd8d56458a1ecc5ed1e4501e62ed807887431c740674343885e24ea162c0f31a150af6010807884e304141a14255820a064622380da82e7087403c415f848a01e20adc5591ad905567168e5a8277198c2f240c580e236dc0778dce80ff013c122807e80ef036c00e80768137211431d40718da6026c038835d06c20d8c1878317018a04ec93a85a302b611341ec413b818a055403840c580e21b4c1ae92d1018a04ec1b692812446057c1628e1924120af20afc0710276002c062808d00d64984369835d06c20db40db80db08aa0c5c04d8e33034e3b7209dc0c500e21b4c1b08317061e0d741b192d124ea0f640b9815b08aa011a062c0710da60d8418b92d101361b442d1928f0e1e49d42b44071832204ec04880c5013602ec06480710da21b3c3698e471c96057c724835d06c209d41b1830f006a09c41fe415f818a01c47258e47044e1b3c368813b235e393c1e9815f0d1a1a1412a80470086175c2ce8729160a488c921875484ab026c05d80c90d9e1b4c227835d06c218fc1b1830f0c8a1d3209dc191027505ce04d807102be49342f692c082b71b44369808d02e60424930817500ea026c0ad8745034e39d20adce29034238ea09dc0c5013602ec064807100be1b3c3698e471c96089c09d808f249609d413b835d06c20724945413b80e2026c05d80c90d9e1b4c3878e4906ba0d841b1830f0e9a191438f863e818b026c06480710da21a4434286d324ea03141b0831d00ea39040d08e5704b6393c08683a109560f043758550821b1154743409b813637b4086813b02ab1e54005413b813637b408686d306c20c5c187835d06c64b4404886d124ea04ec93081730f360f640ba8109089e1bdc15880468277026c57686cf0da246bc0388718821b064404d80c50d9e1b448d7807100be1a343428e471c9e392c11382ab0f22011c02185d7087e169498688d7257d031636786d1235e01c434886850da60d84576831d00ea1c6204dc07102be1b44369815525a20d741b08363061e0c5c04d865b1d3e1684046926102e61db40ba810924ea097437b85ed008d026e0aa86d306c20c5c1ae92d100d6043409d808d24c20954005836d036e036c314815b0552026c062415ba612056a12ac6d10da604ec0468173021249840ba92c906c20c3c1ae836300e2057c93a83d90dee066c158825904aa011c4e5899304ba115405682d30ae227144ea88c1139904ee369835d00e2057c367870f1c920aa412c82551c9649d412e813b0c7e4cb416988e08277394c7208e250d0a1b4c347845508a6395c270857125e6393a086c1550da60d74035805f0da21df4046926102e604243cd836d036e036c216813b019e021c044810c82771b4c1b0830f00be1c5c38d884110661c1c393813b0da60d8418b807100be01bc6fe8e33252249f23cdc6d10da602340b98109006249840ba92c906c20c5c187835d06c64b44035805f24ea0f6437b80d5085a021c93580cf1c52381401e879a8efb05543698361062e0c3c96880711ca21c3c7418e250efa392c94c842d086e4bc4727477d8da60d84187835d06c601c402f86d124ea09747208e53085e033c38b871b108220cc3a18727036605042a9855925b90556348868502aa1684376c07524b5) (ReplayFast.packedGroup 6 0x1b6a6f4c4870a251cf619f83608303021404480830302102c3da873c9bcf018c3cc9253245e4ae400882049bcb022421d878e9bc7022c07a80da9bc3472406d808b032d376e40087ba8ddf0d6c37792ca85830b043c94dd9820606426eac061096220ac8d181429ba716143014dcf809202c26e6c5471b97123c28e4dc9823205b26e3c6170851370e06a86410b0a18fa6dfc24125d901fe07e807e9b77123c2a0851c917b0abc0e788bc9b6f05b492f81210a390cc613c81cd0661171632f824c8b3b16342ce45bf8b7e171434c438387060e0434c4db384521eb26d8c445076136be14d86da83fb072c97d81fd040536ae22983b09b4f425c2d290949b4b1dd41864d818c1e182249cc01d1bf51d7615781cf010e018c95c917325061d7449c4d7d80d2036a330c6610db535ee331847e9a170d7465bc35f05e20d02644c6150549321662880b298db190431f8c6b8b0a1822633c0fd2305318631a80da98bf12ac0a44c518c261b6a5d7c05b072d2e2601e807296d701a48d64b698b360ec25a9c147003e460a429c85306692d3e22a864096970ddc1d74b218cae190258ec31b062a1a6258cc60d0c112bbe91381ae95db11441d74aaf86221e6a556c4d1075d295e01a81f894a3197436d4a4b86ee13041d74951806a0e624a0c69b0db524ee25881428e2b1c5404c49398406098c187832f06b124d61bd839a92170cbc1b049098c220a8247ec78d0da90cc6154833104bd23d68cb859691db1f3c41348d7865e0d8c1ac48cf833a05dc01e8690918b0ddc1cd48c18c220a8a45ec0990e2a097a311c08704f2073431148b7809a37ea389c30f06bd0df604c884d0e250dee1be837b0d310a7614e86da916b01cc927879a91671fac2ae48af8556087c0718045050a2122456d22f0e1a01ca43ac10308f521563db882e90a301348c1484f81c60aac02281cb050a080c3a7927105821d9c04c82bf02ea0d8c8c6484d8e1201ca3d2c06b0f49188e154862284b7008c12d484981064aca422c0632469210e0318e78908301b48ce483b8096460a419c37f233d20c60449312905710e491b4823a28e32da03cc06700f1057e036815e84e301b41384821833e4be240cc19f25e9205e157882080e7017c039415d810a0572101c06304050276041809c84bf021c12f4163810a058a04cc08301310f7604483dc874f01941d3420780c6081a105c0630415081603182048413018c104414380c2050a09ec061027904fe030813e828301840a043db81120f6a1efc08907bd2056231840884c7021c13143e181120f823ffc83b10551fce41d87fe8f9b20ec3e6479f90761e7a3f6c83b0fe51ec642487b08ebf21243af473990921ce2378c8330de11e3e420930e8dd32104374478d8f1e1e323c3c78f0f0d1de63c787788ecb1e3c3b247418f1e1d023f5c7ed0fd51f663f687d88f9f1fb43e747c78fda1f1a3dbc7ed0f6d1e8e3f687a28e7f1fb439f480990462022400c82310011ed641187b48f43208c3d047f590461fd237ac8550de9200e42a88028ff721543fd47898f1220623f0c7890fc11ef63c487bc8fbf1f7c40b4749902a1d2236ac8510da920be42786d4905b213436a4679906219e2413c82f0cf11eee41686788deb209c33c40198dea0062378c6f100311ba637480188d23039c02f86908f5b018c6f7479b821e018493d479581e601246fd479180da45b21fac09107e902de04580b68167022c059477d80d64552109c06b04250fde04883f687f702441fd46058d9e181210dc06b0435085e0358216842b01ac10a421980d6086213ac08f04e909ae047826a84df023c137476d811e4582139c08f04e5147e368851e8c131b3c30445218da21482291c6d10a451476368851c876301b41d8414d80d2053203ec06700f902c604580b0815f022c05740b5811602d20a5c0690295052603481488c0f1b3c303460b8d9e182a301c6cf0c051b1e34d86c68d971a6c365416f811a05ba0b6c08d02d914963688524876701b41d943b580da0ed21d7c06d075d026e1e9809a8d8b1ac4362476186fe464a3adc0ff22f51d5602791848ea301ac8a6474d80e237523a3c0711ba51d160388dce8e5301c46e6472780e2372a390c0711b911c7e0388dc68e3b01c46e1471b80e236fa38cc0711b751c5e0388db68e1f01c46d846ed80e236ba375c0711b65188e311825e8d234a4c039462980d249622cec58b006d107630786da87b3208c3b0414780d2051a1dbc61705410b16708875a857b01a48d2425d809a461212dc03503f505ce2b381c082b701b41db4155844e4c02086c54d0a9e123c29140cf8622494204dc6910d0a1bb436983610da649741ae815b01fa026c047924b0dd60b2c15e409b82b61b4c3428691063a0d7492e92750d1a05540cb80cf1cb6026c12d810d0bae011c12e82d902e5097636886cf04ba0b143678157250a2bba162c6cf0da632220b9c0fd00f9026e72d9275032e03f4369835d24ba1b3c04d92b102e64b1c45e409b8da21a3434286cf05b2091404d85cf008e3c7c285825d8e8e18846bd4173a4ea396c733819701fa497404486d10d9e4ac49638ad3116e142c7568e751d8237dc15780e124d505563428691063a497416280fd00921b4c946835c819f1a14348831d24ba49d4368868d0dae065c067825b021a175c02381550bda))))) (q (q (q (ReplayFast.packedGroup 6 0x3dfc32c8f909e7b01b479e8f4b87820f1c8234f3d80da019c79dcf3d07723cea6bdc6a9252d240e014801b073523fe036806722660f047d448d5910e119444f48cd81b21acc2a748c78382407a3f1c06d00d2019c7d18f4b095e3e5a26cd0f100da01ac03480670fc613644638fa31e963dcc7cb8311095e47bc47f48c7a1e21b2487887e300d201b426c80d901a61ac435a86cd1af6231c2ef847f225241cc48148c7919a231c46a83a520e135ee06c80d300d608a411890f51af6438a3f1c0d91d1a153a0a1c20b24aa050a382c7050fc544a62cd80d901a601b4035847f0c8243d489485a5227943c62719346a0e701ac0349072a0e301b4035806920e20c4487848b38dc622cc42e53518d6a1b1a9a7c01b004e185c0fd534d82d206529a5c893074a22029a4c86d064221929a3c887111a21ec727d2dd1c9d23b635688ed23e141ce87a831120e54d16122807ca68708e46fd802104254d061558844a67f1a4c34b81dea67b131c0a4533b83964ce61598204a66f013c03d5335a3360ec2999c5850c154cc62de916ca65b25cc194895ea65703540e353278c7216142e6532581aa190a28bc51724194c8e9018212a643142c0b1410f8346043c0a1531f81ea0634057531b89224c661c38698a62f0abc105531587ca3732989c1bd08e615c2988c1970336044c906530f889e17ec1c383f6a61b11cc985ce330ae14c2641688090be14c1e40487d6a60b25ac981c12914094c0642f812910f54bf60358215005a036a97cc6d30db54bd635d8698a5e70e44978c57b0b254bbe247851d1d3a1382976c38f0b253b1e2958ec70ce619c4975c5f124721b7a763c52b1d8e4ad2970c69f0d814b7627892db872239ea24ec673093a165a960c35525814b660cb819500a202ca969c3ed08514b1e2bc859308124b0e3db87f6a583025c95fc82d0f6a103a95ec6bb09ad4ade30f857b1d3617c295ac52b0a194ace30b80ad05454ac61a681e7056e0a32954c055016d31ae048808f18d54a9615a864aa53f1794363529b8fda207a94ad067062242aa949c1e70b314a462308648a51f02440468520a51b1ac4363528b88c647ca943c2e306d94a1622f855ca50313e4746527fa2a21b8292dc091011600bc00e860f24b549f61c98592a4f707848cc5277872649be413926d8f8e1282935c7c7104d40663099018a4b70e6c21452598fea1dda92bc08b011e0b4c90f524981160234924524d824a0662925d01502f23eca0c3c6d50e82061a469c1e503d6234a80cc091011611c4213500f811e403c925817902f64062925d00f0116023c7db81771fbd49260dd8196a48715ec2ca523f890e128a91dc863025221fa3e4c7790f9148de0459235811a065a919c03b00e516be2d78698a45b20b43808648a43f1854151507f905a1fd42c9500f8116023c0468fd120fe05f4807521d901217ca90bd2630dc146061a39180a413121c2959168a40f11fc21351ab8a56143a8d4c091011a46962478522a33f121c8cece451095465e74984a0a327075410a518f83a208cc10a518d80aa02ca597cb3f071e2cba8c2c6250dfe215c791518184ae214a0edc1db03ba1a628bec69903ba0d028b6c1d1046e08528b0c5670a9d455621d83750b4a0e9a8a6c10f0edd439609b92caa12f022421c878ea12b03dc14880b29f0f0cfc0b64f238d4e1b8278fc10101b53c5622983b49e273c4c7c3822921c93c4e11282311ee914e629c88349e1f0e448cc4f0b891e3932784c57b0b2d3c1e1ea80db011a0d0248ec38d07222472201c40308023eea782c64b1e071c0441e4f01a352143a77fc10301ea3f0202bc05702653bee2e4821a89bf46bc26f8ef98c1e181277bc10b021e3eba3b7c0610edd3bd602d80369dd7073414081709dcf161c35c86989dcb035431f4ee385a2185c770c0a505450b1615482bf058a05c276fc0d5042a00846fd4edd8c8e0b1a76ac4c11da311441da4e9d88963a72767c19f255205021acc33f06b13b2e19f826a9d8f1f6442e87d71012187c2f8866f0dbd3b1614d8ec181ee02ca75fc0ad03353af61b682550ae93aee2bc85949d6f121427284a29d6b1fec3f74ea7890a3a9a759c7f10b293ac62bc8eb69d5b157c755c7eb10b93a9e27291fb09461f0c42c4137891e147a098c137003e04c2752c61f0dc13a8e4048e549d3f183436d4e9d86fe0ec274dc593073f1fb44034395872a008c1cf4e99905a1c043274e9781f202ca749c7c7105d3a3635986c89d131ed42054e878f6a1032741c52b0abd39f61f68dba9cf71eac3f885931cf319cc2504e2f8106021c7174e758da21b6a738c6cf0db539b60568169033139ae8fc88030be9399e35d84e09ccb0b643334e638f8612a2730d15d0515397641688090bed396e13483409caf138c2b64e558c3e17d2729c3ed0a3939463d585311c9f1f942ae4e4d82d2147a725c52b0a2139262438e478faa39163e184a29c830b641b64e3b8716164a71cc80323f138de27984a3094204941c5819b085606a422c85629c6b19ec36d4e338372036a717c2bb051138b61ec87829c5304a40c34e258eca0a2a711c2d306d9386613486049c2347e417687dd0671383616986689c170bb419c4e058112020c6f94dfd8112021c6f64df79072201a6f9c463081537c60d581849bdf111c23b80da9bdb15ec2fb4deb8c22) (q (ReplayFast.packedGroup 6 0x40da040c9070302238c45d88dd0112020c9b3808104de09b401a81d30496197c07b900284970214044808304960cfc7eb424b81aa021404480f3067e422c844890f1186092c2ed8651112a0ec46d34081830222ec46e9367120e238c0448083125a24fc04081f51266400a49fc0830112197c8014081810602247f58ff101023ffc10f88c31266092c03390590cd6111c1ea4933810602242ed8651112a1894802492d91ca245e1ff891381662346010826e918723440f588c2921f243c7af8227217d243e10f82231f05241e0c088e5117623741ff80850106021c22683f706b600d4011837906fe14641378fd1211a423c74b83b9212524162c08e5c91ef16942eb889491c7239445d88dd07fe186246fc4511495237630a894d1c7237f245dc35110aa22ae47280890106226c9d088f09137239404480830c2a223e9d0894c90ab254c30a88f68303060444d45f988c615720c0c18110aa18442fc8527068a0d4446f888f0f5e45441ab91eb11b9223e73093af0c2223940448083081a21f61c988e890ab2154472808301121034447887c8bf339844728089010617e441687b5274917e61a589330c22245a0c0c181115617e445d834b068a241245dc8ab0bf23984042808711c6245c482861105da22ec716833891c73984483889b0c22238a483c7b5121d238e472808901061034447890711d24ed41ec8e2e915723940448083274a398445588549177020c04388e310c2244a44dce61113517e673088bb02d2147c2908697068217e444d48bb91ca022404188bb0c2224cc416892d1d1124ce1a5835111c524b623088e4911f0e4c44748bb9cc20214044893f122e0d2c41787d91bd224b20c0ce6111ca06044a48e050f661ebc3da87c322a2477445d890f275a4ecc0b48f0b0a3e148434b83410bf247ec49953ad810a022430893ad125a0e4c6f4893f02d23c2c28f89330906139425053b3a7660d4441653b3810a022472588ea921f4ed49d98611121d4ed61a2882ca76720b4486c34506a2237a45dce61115620b2458c083010e243443088de91570d4c1a888bb0c2222aa3b1c35306a222aa0c0ce6111ca22c42b6856f08b206a408181bb03021d8a9d8c35110c307ac145418187fe04c40c08611016a4ec40948860a763022404180871f6e17e47df418191764b5c0c048b19cc21d8c458888ea75f4eb447848b189c623940448083072610343d987b50fda1f0c25484a1093a0c2c416476391ca02140448083010e24b430888e912520d440f5828b0ec61cfc3db840b08b215c40d481bb030a22c29d6c6111295252647280890106021c4a4861111de250c9d5c351275307ac145939f0ec5398673088e50112020c40587b7274b1184205491f9d1220b2472c8e5123e185c309860f11e225344a583511c72398604480871ca920366fe81eb06a23894406492183d21652472ce611242184430788e4924339844908617274a23da9d3c64f03520ad41b6492192424e966fe857b100e20243f6882d27470c142ca4e618106021c0f583511cc14e866fe880b273f1edc1c7840ca73b15e4976539b8bba4a329ccc38f0b314e5e2bd92eca72b00c400f81f8a727074410b539186224e1a9c7c6950ba522b61888229021600f49c79247019202ec4568208a71f00f4114872b234248bc3858209017a01ca9c6c69706394e2e1199218a71303e405a5387839608841015317839e4c5a9c2c3931e114e0e4b184f512e54e0651b89fb0726282a878c3c121e14dfe1a0828f23694df60948ea6a6f71aec268831c86fb00ec1be520b8996482a9bcc5992536192a9bbd2151145145e09085169b9f03cc6e741f784820a3c0e981f6a6eb162401b51538d3e454c36f537386ee1e429b8c4f323f94dbe1b9840107b54db61a08360a6d716dc6d553699c6615140a4536783aa09ba1bec0df06f94d9607d807ca6c7039c0395361889a14642a6535f8c1e162c1f58602a6bb4d740f281e914cd4d7652281eb14a54d6e08082df1fc60b9a9acc1d104354d5e13482a0a6ab1a1c33f868d0d2608ec9a9d203042939fe73f8162a68f01540575339809e460a997c0fd268949561a582eb22c547c62d29338a347121c250491d83962472423c8470ac545360ba8f86a27b14640b75133833e03b43b75129861e0d6287ad1a3074d3fc604180891fe122a64658129115143c688783c722553d261dc8f48a1c73c0c3244aef95de01ca04ec28501391bf63a187db0a7d11a637e8468a10718842d350738c423c8a381c7030d8141c6074822705561e3c3b78707000a01ca823c1cf10891cbe157872e83fb088c0fe4fe38c2a1b6a48ec21f26812466997871c8e53009400d81328137026c39445d5923a24641c7892688270364069865d082611f209ec79724a6468495c800f027917462ea86870ba13d367a6908302f63f8a7a6c17d02ee3f5279ac69f0dbd3cce1f686029e53185c056842a919b036401488cc9e4f068c8a648ff91fe3cd479281791e6523fe47f8f2902f63d3247fc17d02ee3c9a46ac1eb0b312336309860d07ed136626c88d50d8e233447f4fa98af2164a7cbc48523e123567cb84d911aa21941148fa891ab177c46a4fa989b201b4035802900360f041e3839b21cd3e5e26c806d00d6019c014801b10f623542ef85d910ca224c1cd888d07223e247b582250b4a) (ReplayFast.packedGroup 6 0x252462583451c5a23bc7054e6389e6398c3c048ef8f021f0c47790a789e612a2625c3291895428698683d4a137066428f8497212709d401081329bfb00846fe508ba10602b41f28091211542461a28e0aa11f0cac4c5494999160d144a4508ba11642360138274a11709d406d81d321130b4415348fd869623f41b45085815a0f9404890832109311662d8a871889421613a802703a60544153508382d2456c28f4edd9dba092a830cff11a7140de1d285a6a03f0e448dd492d925a3ff2802c7c7107e4b82801c4e30d913ffe549885385da214a7fec51f0d0239d27fdc61f24293fe6472889b1b453fde472889b1a6d3fd6472889b1ab53fce552937d19693fc61948ca29fd704a48ce4fe586522a927efcae926fa35727ecc32919693f5e578937d1acd3f5618e835e9fa3216c8fd4f839012216c3704f7b9b7e329a7afc4e325ae12a2708ce1118b93b763ff88069d9f0ad41534ea391ca20b47518d8a9c7338e4763c35306962a82744c3291b1939866cb8329199138e64728d8d1c5f0ca46624e2d9c2231d2546c34506a62a32712c3231865387636889409c07139c5084dfd873610aa6fbc0611d9d37561948d389b7f0ca46a14da7868a0d4c5494c018dfe2cae41b92e095df2cfc1958d38873f0e7c2ca49538fda254a524caa906562922543c34b11c92a1666c832b1655292e1a9834b1549254e1c88f08929b20dc360494b86460cac4bb49499c22322a39dc12909521cec0c1494386a60d2c54d48eb825223aa49fc4651d3124de0f49198926706ac853492d867e245a494c32314f924961918c00923f075413a491784ea00c40b649138646306a487c3231361243650684ed13fd241e4ad832312e523ee2bd85f7100e1fb41c8859691ef387470b85591c0523c61a28353150d23be4748c5c91d7407c82f855920c123a61a28e1091cb15ec72e48dd868a0d4c1a58a8491870ca457848bb86a604a40c348ab8fd6202a44dce391ca92256970857b1bee17da447c0e715dd213e10f884e9093038c424487d8d4e420a067c229019d21561c792c6906303c476e482b81da49e2406c1a71ba9055615581548ec71164878409d8c224d5a022c0450139194630f8ec68b8b06949904273820a36fa11fc43b106107de032882a8317016c0fb4181885e4dba0afc0fd02bd02e62d993548107185430686130102020c06a80b50166238c01183fa81071854306861301020d6c1fb88e3004602da040c8ab122501e603c860d0302253447280830112021c30893ab11f501e60c0865100f2020c044888f11c901e605c80790106021c0448ff70c2a02147eb833f04d901e60c088e507fe215430c818110aa02e447283ff0db21b5c041808700f2035445585c480f306040408855017223941ff8083010e01e413987630886113c2258ff91fea062c7f2823f07823cb20c5c083010e3fe40428fd11ff60c247db818b1fbe15c42ac88ef03d6250a3b1c0b9010e020c47283ff0102060442a807904e61b6436b85c587ee0de41bf8ff31fea17145288ffc8b8b020c04383b91ff109ce042808326ce09cc227844b04de09b401a81dd07f605a428f8fcf1fb23f5434488f684e70d6c1fb8035070a39341394079830221543b188e50112020c03c85c508b2247a2e2c0b90106021c47283ff1ff2171401183f708963fd41e08f2d009a012c7f283091f6d171605c8083010e3fe40c08855010a3f4447283ff0b8a113c2258ff507823cb411f8fe506123edc089812c847f07d4121823f0cd5171604180871ff20fdc1bc837f1fe60ee47fa40798302215432888e507fe1b6436b80890106021c9b388d100f211643298a510886102c1fb87af06fe203203cc18110aa19442e2936711ca0ffc137803507ee113c22580790112021c32f85d110f901e604480870cd601e443ec905112917162e2818110aa09ba2e2c18110aa4d9c05c88e507fe020c01a81d307ee112c2e28fed1fd20f0479545c59176230c2e28246901b17444018895049716042fb40b98302020432888e507fe21f444d8619017203e407a857101ee194444d80890106021c12590ff21fa42842ac88ef101a250a125d36704de09b401a81d3049506be0428089010e47744018dfd0bee24dc33985128173194444d88e507fe02d4042808901720d4448688f1117e37f4475880b0fb237a447440b987fe02cc0298049016a05d405c8003018202140448083010e245c87f9091216a3dec0c688bb214201cc3858749035e156448f48bf82d2148243ec1810102194447283ff120e035407c835b07ee00d40118379117e22ac47283ff016e238c48681fb10f922fe30a80a1117e0d4c46e490791ca0ffc42a918d016a02cc010802300a60fec1fb844304de238c486887c91c705a4458c51f0d2e0d0243ec8e5010a021c458887d210a42e485b818d0ae2426c2ac89430726249243ec87d071a24a243ec1eb10f922ee0f481e511e122c604280890106021c206908d0f5e1ee40b487dd0eca22ec45848559136194647280890106021c42a83510ca122ee04280871c1522ae06a826f006a0fda040c18111ca022404180871176020442a8651a752252a040c1811176020c0438907010219440f086d51c4a22aa328c087011242d40418ff711ca23741ff88e3016e014432848e38112021c042909101063fdc0c786518612))) (q (ReplayFast.packedGroup 6 0x2bac54b869f0ffe4ecc17584e3257a29c23c2c5f50522094c1e989310f0a2bbc472889b1a6e2b9c7ef8c7e95df094c1e9885391ca226c6bb47858522094c4298fff04a60f4c3c24aeb89f22a4e35984d68f0b1e1462e932118f91e160ab8e0b0f0a1f646f48e1090a717d4148825310a631ba52ac323185924c672e891f235e094c1e9893111ca287c52a8c5b1576055c70587831012092c69985d10bb617645774a5592620f4c12988e5143e397448f91af090e295454782ed15262b8c2e885db0bb2294c1958ae8952716043538edc94ab0f4c12988e502523f7c2438e5d07a629546408e4718e211c470683291891295612983d31e42176463d85810d4e189493c824a9263094c1e98a231262317455f81571c161e1439f87d91c9634b4238857103524b5c0c149319446397412983d314aa2a4c57889311c1a3f92498c47115ba24c47168e8895270f4c0948fdf191631f462582d31c1a24b42388411259631d401980230a560e4409a904e94ab121c12983d31e42177c2ec8b1f14aa2b945498aeb03d20e4417685790d4e167c2cb4b1f890e04a458f8fdf82ae37a48f08e0a963f2c7c63e4f219cba19942218af2963f177c2ec8b1f190607a42bc83910b2e129c751c7c70fed39762278af29c8b45946f44af384ea00d49654acb890e13cc74493b30fa92b2634f852b23792b061948cbe954f0ca44f3493189e628b247dc62124290bf6081847e852342d414885f5235e0f4c56c82fc912b0d4c1a58aa885fb094c17e86d322b61b6c33d8931154e22547fb8353157639542bd88070fda4e8a44ac67b11f62b0444d84f5112a121c9db8e5495830d4c0948ac9156f3974722884a91f719ec7fc835315ae2ba42438e550c3e201c79087c30a6e2b2c26b84e30946423447d4aa784a62adc5538ff706a62b02553c25315e62a9c5738ad50d3e15ec24385f7100e1ffc175835715052bce1a9812911ca2b246bb848715bf40142514ad9889e18fa564c4e309d2135c7fa4ab795e60d4c7fc49319412456c55b893115ca2b24566ce3925c12b2627184e909ae2b22498d15b06a604a4566848710961f0c25184e309d215b426b893108e611ac1ea4acd9802138c27484d71a912ade6c18af1090e0d4c094884b23f21f0c8ee84a30a1a138c29b84d71acd0bf69d58ab71fbe3a8c1a98ae115b22b7c5668e550d3e15ec243880705fa1ffa7efcfdf26aa4eb4279865111294ede40393b38f864ebe18384a2912b225456753ad8ca22b5a9aac35302523fe472e884b09e639163398e449fbf4d547ef8ae6a6ab0d4c0948ff911ca13cc9aa8d76a7574eac6968d431a4a2afc1a991f91802477427184ed256a346c1918483257a306a9d5ca2d27562b4c6ea8af0a7570d4c9d293a989e630029d2d2c71b05391e744848709e6391a9d0c5f7100e20e49704aa795ce2a1c55348c391862a9298dd31b25954df62bc907ea6df477c253535789e24d567248e88a6430e4409484871d26129a986c465108d4b1e8b28e88a4f3201c3e187f3094e128c1dd85a6a3b72074324513f88ca192287fc6a70c421b7a55bcff706a62adc55c50fd8af624827efc57b11ca17dc1a9880b1fbe2b52767c1e11d9d43c627191eea17f07041b650b98a5647b285ac69b25f1335e35885cc99a7335c3108cd2a1370cec84d50a786963fda84dc69b0da61a6435a835ea11b4c1418588e4a10b1b1c36686b309f92ade55b8651158134f630f86251a7925261c280330d361b4c35984e126360bc40a342918bea0a444a44ff3864e2d927efc7d91d13121c95a4dd5890e4ad42798e2c958f128425983b90ab924ce4998d4f1ad63fcc6c3493389e224cc298912d226e0ee488d49339a8e2b1c6ab852b0c4a24ca542c03705f2292624986988523113c1f1846d01aa03646228291037e15c2148c669059e1b4c4a08c45235e094c1e981c505222a14524834b11ca3754744835f21163f7a411c487104637a2524c35f21162922542c2cf0da625045b68a8491ef4ad4411d1df09410a46148842b059e311413291af04a602441e9803700b21b4c4a086db0cca1a0433d867f0bce175c1af831709c2208c7eb834b11ca4c1447b90851a553fce27385370c4a44fa7ebcf7b1fe639841948fd6a117124c0a28e669d4f0ca46c14e39872239ec41b4a499c7229241a98ea71bf93fce7f98cc8a10b3a247efc3291fbd3a9e1a9812911ca3a9c65850838252257a716c69f1c59105e20b82a71cd7016c1cd49498bea25249658029012205424a4c5f5188a252414a8c4d03860a54965802304ca07e401480911cd6036a78ec31f183539ae23a8107048619b24a4c5f5259600a44a482a696db0c9c1948b6c9cc70ca46534e2da3b61b026fecca711ca328a475c7ed25e5208e281882313b6257c47589e0989b11c43774737998a2a8c6518cbb1c961cdc7144c4581220b4c49692cb00520de46228c47a65210aa622c2d3125a252604880a501b524b623688ef889e19a22fac3e907ca24b484185f5211a02b41ea827508e637f22fac0ad21063c741f280ad2106426c845908d210a1b444a083d50202041475f842b024a23bc1c5814f04a60f4c2fa83451fee3a8c7fc8e631c1517d662285f512920d2c30f8c4c9293239444d8c7e8beb2524735834b0bea311c40387c3214d25266408a87189d23be1c5814f04a6) (q (ReplayFast.packedGroup 6 0x49ee27a8c00a4f315c42218150954302ac52c8e0b1c6e2a821b4c0ab14b2382c1b48e3785a623bc15082a307ee014c01a80b101f238343368e370c85146e34b851b06812a8670580ab14b20f4c1b48aa11cc1424e33b84a695432a846658d8d15c234041a79092954349e41948aa0a4f30ca4662927b19291e360a788ba86d329641b48a4114964ea21b4ce0b015629641e9927906d22ba45598aa907260d2c3c6436986d2334464d927b87260d4c3c6c82f105a1edc3fa90a686d30d3c0d586d502521e343a0818901260da41515093905e20b41c987b70fea10348498f08a4f302ac52c84f324f60ca45519279153149ee2798353180149e62bd91e1872647521b4c2b506d147562c9919da2be4b828b2c7c70951429e9c2840d2127078404982a4a11b14c4944504f8d72141426b4fff9cf62caa7fec6251c593fe628292bc9fef0ca454c48ef888623ba7fac49702d6147a7f2c35712253f7e3f692ec9faf117c42a4fd5864629ca790c9411b413b9e1a9896a9dc30d5c4944edd88860fda763c6251e45391641787b7081a024c93d82a69c770ca464c4e118652325a66bc5d919ad35ee6c384e51aad348674984a8996f12148ce4caf999a0ca46d04b5d872646e2565c6d305e23b9a562c37f08960fda52cc1690a3e1a0497c49338e7e209a405c32716b91e2e18f8c308e7705bc65b41c5852202ac3c589310da602441e98941038a11c42b8856d25f206a427186830682053c708844f0cd20ad439d894311fa3004655473b8e760d2c1a98aa3153e0e44411473b91fa391465d8a9f07221cea39cc4e915891cde8ea8e88838b0a440e2841786821a0c97c41c58da6250414880ab0f1646bc0a7880b02de07141af908b082e250c39b8d211a62345429b92888e6f1cdc1948d291a3e14ac6bd4737993e32ac27dc52b2511105e01992cb089e11b401891af052213ec7638e610e6e105c16781f9054a024c19488bb15c11cde65c8ca9195d13ee1e98291235e00cc965846d089e00c47eb87370696105c15a82cf03f20a94049873906520c9c52c441780660a84335841703c24e542ed8e4b09f624ca39bc73706a62aa45658a9e8e6f1cdc16781f9054a024c41788bb0fb237a454f473785420a8c0f080931c961cda39cc1ab1be21ce41b4478b8da60b4c15082a3125a0a749658683006605bc1a047398e721e2a055c09105220f940558e3a9cbb006c01382a3054a0b3c0fc4e5583d2392e2bd8e149c774be4341867b1c2201a40358fd481570f9404882d31dc60a8415184150156383433680db0c86009c71bc5db03f138b62bd93089c23054477080da9c170cfc7fe4d77888611fa6a3c6b10bad2bce06a8af29a5f06ac5144d238cd20b3c2f34ccf888615b2654c6a90a6e4a5a63ad2cb088610aa62ec4f71451316e5b68cd8838b07140b780d500664b2a58fc5311a8d202e00f816e8beb201c3f692f0852317d414880ad10162c7c90690930331312e0108274963f00c413a4a8d83764c42545d3a51b2d2a1e194832b164929c6194889b1991248601181f890a700c4906480b852217d412983d30f0a2484545880b10a524f619489da90a73fdc429834b18ba328a429cd37150e32a2405ca8b127a248412983d310a6202c72a83d3065229c2429c853151a0d2c62e8cba924b0ca44924aef86462ffa564c32919752a366608a871aed2a2e49e89211262094c1e98c4b151a094c5648aef0ca239545458d2a95df094c69b8d2f1bda1a7c295880910b61b8a564cd2718ba348a546c931189602b41e98a8d101637b472a889b1b152a365468e55100e201441c881d18b635ac27992e0951b35dc5778d6e927b2484369893104a60f4c49e8a8d214e25046554a8d8da60f4c4a08c4b1a8a34a43288d3094e337b4667493d9242094c369894107a624f440585f70af639546d1493d8da625041e98d7918ba3612490cc6f154e24c462589211a8234945648d2c924302b44988c4b07a6248444d8a2c926300a45384921815a24f46ba8c4b0d3e35b427986c1106e24c43f886730b2a24840f08b51128f0b2c15347858bea0a4412983d3128e1e145468c751c163fc4129857b11ca17dc1a5880710121fb442d8b1f194211c471d8f289c171e141e9880b1bda37f619489e298eb1e14369894107a631d469c8a87195531d636983d3101637b44a08a38951b1e14546834b13bd2a3612983d311ca287a3c2ca8d05a61e1449680292595251e2fa8291151a1b4c4a0825307a6288c4a38d4312561e1463a834b194d31d61948dfc928f2a3405683d3090e251c626847107c63ca42b6838b09c612841cd87bf00b247740cc814f1bd1251e3698941015a0f4c637889b128e1e147304c6f8da625045204c5d9caa2a2e62d88031035202e24380ad07a6201c40587c30fb237a40a78199024a129c1c58f2908862a2a62dc61f256e19241c584591e51312e04881bb26264aac2b84c478266066258fc52b23fd2bbe2bd84f327412b9e10785d0951b024422792cb00520de49948f2895174b2c0cc8a898066008c0994a7181b24b2a498c837107e1eac3f58e369137121c74487d50fa61f0c3f28e368f0b02b404882d31c1a24b42088c46852317d48d7825307a60a443c28da711e20d4c1a28a8b113615ec547489b890e0d141a985f7100e202c3ec850d1d1214dc5468a8922b6) (ReplayFast.packedGroup 6 0x2545348e9b214d02561c98615065e0f4c09483530f6602541c98e2d105a2394417862b0c4a1fd43e388f3270a129c0f18eeb0912122c37c492f8c2618545d98a610c4a0d4c716492b8c2a299c5f683531551239e1a68e288f1b2a84471418386ae1ae43098ac50c2a17342e88387041e0fdc06a844305be19aa055c8e703061e3405583d3125611c42b68a5909c6298c55f8abb03d615ec92187ef0fea200c41e90a70be22af430d86650bb24b84561492ba16a060c473892b14b22b0c54d832306ae29d2495c1831b7e0f4c0c188e706522b0c69c8d311e16238c2bd8d1f04a617dc4048fd0924f1604312903691cf060c3c683e501561b4c695894108e215b4271809107a62d14473892703d624bc49593bd194d24be238809107a615ec92187ef0fea200c41e85f10c3619a4970892f239e32aa493c927277a328a473c8e7277a2e625a2cdbf1e420ca469c81eb0af6490c3f78803214e17c469f861b0cca176c1938b449a571b4c4a08d2aa7932f047fe8bc29fab11644234d2b8156060c1a993c9279634ac7ea8d429a57282498884f71a554f2e9e58c011a854f2e6008fd4a7932f246008bc909ee2efa7ead3111a713c861948bc8958f13dc60047cf8fd61f3c3e386a9158d2bc62989296958f12142988ac695bb0bc4552c6b9063922e624792bc830722e40c180ab0da62a9452c894115e12a9652c8aa527563f52552ca59216a2ba245cc1830f1a0f9405580911e422b7452c88b906524ef45524add94b22b7453593c789e60d446004f218652060c0558a591e422cb41a893189e4329647708aa2988f46749794c43869a2cb25b6c0a3188d060e055818302520d4c9e093c71e424f240f590b516da310a9e3d3c7216a0d5c66c53c98da625045fc4f218da63c829e3c32714824ee44c553c597f24ee458353c3864626f29e0c35324f54ef698980da92030b64334418386a6060c59690b514711d06238857083071e341a983e501224ef4596812906a6249497c86810a3e053c36a87410646060c48081a9277f473c1b653bd86a62cb41ab8dfca77711c472b53b98d6a4e829dbc4710cc94eb620692c30b2d2a7604b8a9c981b0c7c6064fdf8fea4bc2705cb7b063e2e823c6ce0b11c602ac3c68fdf14c62aec55f93ab86a24c429cfc57b03d616527efc0ab0f1a3f7c5e28ce3012e0f4c69a8351273e20ba9d4c3291fca329a7efc78d01563f7a9d1c7ed0b2949e602980b69fbf0f4c7ef8353105a20248539279262234e49cbd1e31a6549e656283d317822f245e18e2d0d62176430d866524f217327efc3531fbe3fc41ab931126530c8c60b4ff186a64c447f84fdf86522e641ab8ae586462dca494cfdf10951e3670588e301561e344948ab1956229ac572835103d60e4c8cc49298156382c471878d07a624a41e98fd506a220b440493291c522ba485391e315c54ca61a893969fab1b4c4a08a6e9253238c99483511fee0d5c7ea8e2912513fde1a88ff71c520ca4551532991c60ca498cca5f06ae3322714c393105e212c47287b70fda10341409384995f0c8c5bf478d81561e3456283d3195e32660948353158a0f4c5498e2919313d7e24284a2953b0e4c54e4c998da634146878c990d360d5c17886b50f720fdc1c2931895272ed45f78bf9072620bc3e384a9094e138c241848515262f42657c6bd02520d4c72e8e3b012e20bc3db8323081a0e4c61f8357195d38ee6828c9906ae38ea72ec12906a62ed45f78393105e0c8c3e38b7f0952129c27184e909064af45e84e29812e3d7a554c82d1012429a3c6ce0b01561e323dcc0d515511ece0948353081a1ecc3dc87c30e82129c7148483029e147a3c6c35307a620bc3db878d26524e5c04b8e5ca743177c3635397905a20241e990a726224d5668491e31a054ca61a9882d10120f4c9948e5517e2429c8f18beca65320b44048ac507a62ec45dc8e2d214e186c5d985d919ae199493cc3871db91e361a9832324f24c449948357181222c404b878ca6530d4c09486d5105e1f1c98887b70e820f4c70880971176102c0c4814f08b206a428f81370ae2120c251932189d213cc6a7531183d6392a93cc353064649e41ab8b7b1caa2dc293cc35324f20ca472a8ba0a4f30ca45cb51f786522e7a853c5810c4a17c2849c5d90d8d3d7e41787b71cbb0e342064e55872639162bd907e965b23ac4254aa1954223440408b2c9c6f0d2c1a88b98999f1fb49c24cc98646296a64ccbb5181a07ac5b6c2eb1b492cb60b48c469553110c22788ef23ee1992550c03104dd2a7641787b708190da602980b081571b4c4a08369015629647058e371ef602ac52c83691c1638dc4a18ac507a62a7497c867b0cfe34e41af8e2d0c36189469f85d7041e39545a24a9d8652323c41687f5272e328a48ac1e103d20a841678b2c8a371fdc3fc87790f8e424c18643699c1602ac1b4851b153a02ac52c8e0b1c6e292c04883d3122a32646648ccd072620bc72287c702a23d7c6674a9d94b238dc52583d30652368468783931c8a0b3c5b6451b815629647058e370a362b141e98aa11cba2aa454c92f90cf62a8c2bd839323aa138c27484d7153939761a5882f105a1edc3fa832915d22acc1c990a69543382c0488aa11162053c09483531cb92c9e1958b269cbb1b5445d87410126060c1518e5d035249e2984c4430ae1)))) (q (q (ReplayFast.packedGroup 6 0xc0e41786dd11a106be5308d7882bb0cbc3e980199cae121c34f832918024b849d98837106a1f543d581af0a1a37a4251853b0256049c181815d10521ccc2c1857b122200623e9ce5712590a4623881c58522071479480ad06f239ac15246dd84a61f646f4814f1a15092e1e9824b0dba1f4c6658aa91b251f4e744852b0fb2217455b8cd5069620ba36eccc3155235fa125c3d30dba47dc1a8882d1012429c1948cc68157160424387d3100a20a46f480ab04952aa61a58aa88dbb37542d18351105a0ca440486dc956f189435386de953718941c6845f22311b768538cbc8d8b121c8cb4185812a0f4c3628185153624a42bd8ab7090e2aec744850d12560d441ab8e2d23f230ec36e82eb0de92aee2bd87d9105e0d441ab8b8305d61aac4134ab7a7562f82494cbf106a224a254dc3d312a62a6c6ea93ab06ae2a861918b7895372a6c54ec35124f52a6e1ab8a8b86462dda543c3931cf5254e4a98dd506ae38924a9c32306ae30aa48ac39311cf3f7c3e284a0830b1b1404a83d311ce061448a8ba7199625261a892c6922b24546ea93ab173d24566ea8cc4830b121c1a58329125215ec71688e523f2094c8ee850d1bd21b740c248e791ce2e749d58cba91cf0f4c1a5832917c24c44494489b91362e746498cbb11770d44714489b86960ca45f0892911ce33da405c34d105d1b1604a86c505a623bc1ad8785838a0a4495946c58a360254362889b11762b84665878525660b3c40548bb812a0f4c0e28291015a4acc15282cf03c222ec48a8e8912a61f5248accc3064e2d5244dc89b038a0a4495982cf06522c9a44dc09507a6071414880ad2566226c1678a868d8b09dc19783d30d8a24546658d8d1496340248ac2771292298474487d50fae1f643f68809105e37b41a58253193624549c24a6199ee292c661494999a235e4684834b24111b1613b832f129229842438e2f0652325427a86c494c333bc65c8d6b14970d2c315494989e63754496cac90af60ca48f08c928d8b0e4c25087c50fea1ed44049385081a37b40f0809304a60a9228dc9490d8a0254525817507a604a41a9851b0d7a0d5c64c878d125a29840f5884b23f247448ee830d05d630dc7448c2c94c30f4c54d492d9b1235d41e993568a370d4c0948175235e0f4c496878d0912326471d83570646146c61f492d925a2a2c3d98a60925b24b46d04a9388e20d6a525c1750d8a292c04a89490da62504549467783d6212c813902523a21f0c18686770776128a54dcbdd26ae2f9a549c12907a649ec5fc8da11b06146c243884b274a343c3e18d972776128a530cbdd1c8e2f9a4a4c09502ea07141fd803306b6110c2278e0d0e761b141c38385129223bc167909b18b5252604a86c502ea07141ad8443125f113c7068aa6925b35d47238d888157094c05548b1812e0622362c175012a22c40e286c50f1a4f041a9892d26220f4c1a986d3128224a2496c12907a624bc1a98b2c8f1b11c43c6857106d624b2362d3c102ea22c40e283530252025436986c508e215b42718941165a1ee68cf8d788d8b0d4c0948b2d235e0f4c49487b925960e1c42591f90f86200c85389490c3617c433984a309c63a343628d7a9293335c6b993571b0d24be5ec935717c524ae5f08e8917d524a66c692c71af1241607a80ae91e7138c60048b182ea02541fd8035006605bc458826f082d22c604a83fb070e00cc1ad844f08860d4c0948175235e0f4c706873b04a6239445888ef059e23444a48cd7120a2adc2738d5691a3239445dcff319a122c61e9835302ea0d6c221844f1c1a0fec019873b04a6239447782cf06560ca4594478da596008c6269313015d102e1c884f51ffd06168b180ab829e0ba41a04095812a02ac309861507a61e3445d8ce3157e2f1404b8d3503d60d44416882f07b21ed439f828b051a102c12982b508b222c40a78185035215c46968df106da329a45dc0ab0c2a184c3c6809511762aec30a93ab14c522ee45d80ab012a0f4c46888f303d60d4c72548f386a618541e98bc923c64f22468c3531a7247e440190a7272d22ee04a80ab06a6185445d93110c2a184c45d857b06a624a45d448bb97823fc41ab93288513094c6f640958156184c562861507a61e3404a8ab10c261854144812906a612243d9c1eb0df320b442587f523a20c3433a85948a370d4c54e448986a604a472e8a92851334145f7809702520d4c45d882d105e053c3da873f0f8e04dc20581891ab211640d48eb70ae2362204ac3d3012a0d442448e2901561854309878d051202541a883d3105a20248538ae30a36478c574451b87a63b847fb42898912025405586150c261e340418079012e04a41a88ff507a620b441788bb07b21ed439f814f0816062428f88b1033a03bc1c2825326ce23441fb890505120a2c09a842d091724747da4489812a02ac30993ab06a20f4c4168809214e4d541918c0906ae38420f1c1290a363c2204ac0ab0c2a184c3c6809503c6122424580ab0c2a1be48f18a6e8e2b45943fb46f9815618541e9832f0c560d2c98c462b872638b441688e50c561fd43da9385081a10240f68eeb01ca1c52245c1e309120d4c72a448981561854309899683c702ac30a86130f1a02540f1835716f60c8c8f18bf083c7382c35c81e321262fc20f1c3291741025603c861507a624ac2bd892f0726) (q (ReplayFast.packedGroup 6 0x8c01a835b089e46bc69a81fb03d619dc6a181c519ae306c69d821b063e329c2c18b43071e080233bc15d00324ea2286c095003205741fd8387070a0d6c22784430c2a383465383291a86071478e424b8c2625020aec15d0496184c85a424b82ba006404a850d0495160e2ef82d9049114368d7835b07f6113c1c38cd70886060c1e9850d0cd60b64181450d86b6113c2218183235e0fec1c38cd707a6177c1814201840242aa181c303214e201c40487ed105a0d4428643039a664eac5e1424b812a05741fd8385070e0d7c0e2c69b0da60bc435a869882bb057400c809504960c0c0e282911a71071604a830300320712286cbc121fa2bea181c6131889092e0ae8019012a0d6c221844f049634e40c18291a7562f22125c443089e060c0e2c3570646305c9d58b7283071854706415d8032276c181809502ba0a4400c834b0652060c00c882d038a1fd49cf8bc883070f4c1ad844f1c5a189469f824b0cca060c1af41c58c2607120aec019012a0f4c181857b0a1a327c6558ca10a56057465286770c36160a240c48125c119de2f892391e69160e00c8095235e0c8c1958bfd1646176c573450da35e0f4c1a583291a5234c4295815d105e47e469f87d922a2452c95a91eb1a3e120c8278c1e89130b3c153430380324182125c82d0fea176c72592f103d22cba0b7c38f23a905768539239156d0396175927681571214041c39111cd01e693687f6803302548d780190c2a01e4041861306b60fec2168443089e00d40198023070a0e1c1bc81fb04de05740b78cd715d604cc0a480ab04960e4407281eb1349039681290b3219243147f39067218e433409382b101ca069c258876e849735d46828d591b360e3429b83a5221902ae04a801902ba05bc30983fb004600cc1ad8443070e113c8d78cd70ada138c2b881a90c2a00d4137808307a602ac1a8824b247a20bc8fc873f1006429c9d58583260a22c4681424b86a204cc39d8199029e092c41791f90fb2200c6f490a71ae502ae1e98095235e006430a80830c260d6c22183fb0066008c01a815d070e113c0b78cd70ada138c137850d0156092c1c9923d25e21fbc3fa8803105a429c1a98a6881572f640558bec82df006404a861306b6110c0ae861507f600d401181fb06f200cc04191af07a605bc51a8303026a4b5c24483510ced12262448a6a860715b42718a3502ea1f4c0998199029e208c6f483930fb22ed416fc351105d05be04a80190c2a020c309815d06b6110c2b684e307f600d41378023070a00cc8d783d305be05bc125c32f0e7605d40998199029e092c1a888bb105e1f646f489f08497092c6f488230fb20e4c417834b172d092e1258bac85bf025400c86150106184c0ae835b088615b427183fb006a09bc011803307a626841a8882f0fb20b7c91e930518021ee216fc73b026606640a78de9159235e20b7d23d06ae05bc0a383410d160616270850082bb006430a80950c260d6c1fd8387089e46bc1e9815d19ae061416f8303072618ac5f38fd717e518ae1a881eb23310c0e5da8cfd129233d216fcd7517de25246c44185812a006430983fb070e0d6c22791af02ba335c30a803504de0de4019844307a606142bd82df06ae0c0c45d862b090e02ac5be8be505d61aac39b462b97ae3f5c5ed4303a756143216fc32f0e7605d416f80ab060622ec315834b17450c0e055850d129233ea16fc303049722ec5258b9c830b061416f848701562fb46c38351071a13c48cb415d812a006430a83d30f1a0f4c04a80190c2a184c1fd86d902ba092c1ab86dd0f0a121c55d892b1d120d447148d008f0b33dc45d8be08dbb15ec34f86dd090e375455083511c52458c1758c068dbb2a2c1a88e2906463012125c38504962b2c1af451b8b9a175c2ed821282bb24a44a98929113637547174019a16a146c00c86dd012a1e145208291154e057491e8ab08f0b006436e8a41012a23443c282cf211d2346148892f06b51f4e6c18ad3247a2b0236ec019012a1b741e9878d8fa623443c68d9691a3375454e8be691870e448cb47d397ba360c9e38d6c8f1b37545fc835127491b7604a80190f1a1e1416986dc8f1b0d6c221844f1c1a1e3236ec09507a6006428d88c3015a1b745388c6e8f1b0f4c36e8e611d121f646ea882f0696336236ecea7197d168e1c991968b072b3c0558ae28a1b2eb45d980ab8c4a1a9c05588570dc1006685a80188607324c679834b1ff90b7e6b58a9b1ae506166788cf91a0614ac35380ab10ae2ada0aec291247a1e3200cc095030a0a4428d815d00310a462218a92803300642b8856d0522138c06a844f11de199416f8303090e14340dd8583275628e22c1cbf1174e0e4429dc34b232d143653793ab15d10b7e1e9869f25c220dc3f883290a1a06ec16f85db0a7602ac4f2453ba5e632ea286c78d14be4eac551401987a60d6c1fd88ef06de0ad400c850d247a2acc53788bb15d114362b881a911fa33449d58ba686072f849d58d7880330c0c00c923d06ae0dac664857306a223ca00cc32f00310c0e181923d1556299445d8ace860715b42718c0106a2168a148c93101224b2c377802301ea4be498f80af0d0642841a0415d830a146c04a829102b906be1bc8e6a82bb0f4c1ad83fb0886113c477836f059e383413b832f02ba06bc24383030696334464d8e571229) (ReplayFast.packedGroup 6 0x2eb69229242966f47ec8f58c2694d747ec8f58c2893cf0e7c1a8899c932f13945ae482386a22f72405c35117bd0e7e15b81691baa120c349869715820d0439b802719e24d9c129816906ae1b4c8e4824b07aa0f9445f852720b211446a3839f06a22f445bf8bd317e61aa417588570af220a21cfc39f0c3e18941a88bf4873f17cc91c86e4856f29ac40582b7073e287c4fa8aab14690e7e5ec839f069a2ec45f78bb317810e7e64b8ca2856f202c35e839f175a208c1a586ff105a215c3fa852b23d60adc5558a3f19ea2dfc9e2838f125307a42cc42b7a3f2477436a8765132e34345da8c0d05e24ee44948b3704a60ada4cbd3ab132d208e4058bad199a208c55589e69047208c64742b783d60adc143409583d602525d6ca6b133a29ac4058cbd175a0d3441687f519eb07ac9cc4bad99ea4eac5d64cbd992632fc5ce835103d620b43fa93851a0524a62958341029e24a260ac3d7132d24ae231884690171b4c125880b146e202c53589e3143e28d430f8ba5069a2682405c6d304960e7c51f8a6b0da6092c1cf8a2513d232f44d3834d101624ac5d287d90bda2ca40a78c1505d238a265ec6d30496282a1cfce610a560e7c743889b0dfe47e442b91dd23d62dfc1788cbd17893a1e730852b1d0d394637f88571ca10e7e730839f069a1bfc42b8e510a561bfc42b91eb23f247745048b29029e305417889bc9ca314ac7284e6194d626741cf8a6b069a280441687f525e6288a65eccbd18292e962958e9a873f29ac5d289e714d63984295861f073e3a6e37f8c0790ae1b921cfca6b1cc214ac30f8c0704f715ec325827b05060e7c2f94e878c3e301c89f4e61997e327c30f8d309cbb143c3ec885d0dc5395e8fd8d491ca3187c3724d5581260e2c1e98d549c9f21748fd4e478a5614c46a549299252143a71dc6a90d56308a717c61f0be538a60f589149c4b14ac2988a0e9c233e0c2f949ad935a0c7c19389768be715ec2f94e0d82920c72705c34b06a22e826f8c62525892f4e8fd8bd320e62f3a6dfc1eb051636249214a6b8d3605a45358dbf0d663c2c24785470a4635ec1fb82f9173f008c5cf4dbf9baa1a5c6df4a6b82d21a6c53586b3091e35ec6f4c2f106bd35ee369917d0e6d29ae0b48d7b0d2e1cdc010849714d537560b48e4d15972b2c2914dbf82d230526cbcd1715e31aa45784d898eca1fe26bdc1690a4639341f2854e883310640cb4d3f8722468a5d2cba51a7e2e626b9d29b0c9d35b61c886c49ad711947274d5588b2109269fcb9d1a562e82698c46525ba476a695c4f111cf0e4424388e69a2b20b42bd921c936b0c7c4da4c15982a1cda5ecccbb069a2f62685c4a71d464bc2682cba906a2316e0f58e149747316c5d14d03871e3c240f58b98999b0d444ca4c97992e2ecc6664ccf999e212a411c82309e20e4444d86c490472ecc4ec428987ae0e4c8d188230f8a053c404828906812b0e1c98ac2964b2e740f38b2499fb1b4c39b8341006233f2680c38302b533f601a849903b533ee1c991a319e73a8c2cc4c7587264e143fb87f50f8e20b4250848518e933c60108031173d102623084088faf3a1c3eb4cef832a065c66bc0510265334606a854e999320942ae4cc79766265a662c4910d3132f60a78b2899730f4c1c58422994b14dc650d1dd0a1d326627589fe992b13c472891ba98eb32b41a68bca973f04cc5cf4c6f871a117c27891e92345316e3ea87c3234531366108321168d304e609832116752dde29890fe966330141908b3095632ac45b948258fd6209257fcb7706422bfa622c055033130fe1c6919698770c9c59d4c15804200c45354c07903645443724bfd8c3e1aac36f4bed889a0fda5f5c12503292f6e1918c1097af0e348dd45a9907a20042d44bc3864626d25d9c48707ae13c41c6845f094210245d3c7b50f892c467208b109747121c2874b9f832a066407a80b2972f121c8ab4b838c3e19225a2c671232d2ca624391aa964f01a4035831c964713c461d4b1f89ee3282535c13314d52c0627a8c1495d70ca4195897a95cf28c4570c4f114192b4e193898e959711342a74ac98116024406880d7240d2b0e2429196957f009c06d490d957e13c44864abf958613d455f4ac39a2a13bc6984ac1811a00b439b4abf89ce355255dc32313212ace2c0861d0be52ac630f86ab23812aae1eb892a955303dc1714aa181a2071c91b4a9b82ca1cda549c4ef14210bde17b82f9006d29c6046808b033126b64d6832112f529be53783630cee0c7c4e04a6f8cee27aa535c195033203d40e34a6798ea10a2530c9b7063e278252fc37907ed292e19189b692a7018495749498c421922498c5d30b9e24be22983ae925b0c7c609492ba3f2477429592b5125319c494b4513829e144a040c199032a02041f28de2922b212c41691d107b20c341458093249924463e1881e91ef121c47b48f3a18a12c483348d1874a21f245dc34b13cd22c61a889a491370d2c1a88ba48fa745448fd47b98a562c7a3c6c1eb03d22c023c5c52b23d51e161a58351174d1cfe29b852b1aa91cee3c58cc28e6f09bc1a046dd86a60d44533467786520c8c4d6450d89ee16541fdd15f0d8108060f58afe82bb184c97c4095871e3c2200cc0950c261b4c4a0801902ba350c7f2801902ba3dea04ac01902ba338c2868bc5012a0fec1bc8387070a))) (q (ReplayFast.packedGroup 6 0x143468e4ba58a0e1a6c67e814f174a282a5cec303173a1b4c1258bef18421a743588c2717ee2f445f983910a6e188473d8c06984f121c1c886c509420d343df8cd324fd30865f784870a0e1a6c67e814f182a2f6c5e84c15890e0e4436284a1069a1efc6528cb497df329c5e28bd91a352f6e29b8b80973b2e741814bd9869a32a25e1c34d1ad92e7647386d304962e748a78ca91a392e765e1869d0d62187c41a8bbb0a1b143468c48358a6e2e7436f814f10ae20d41a04bc38a0e1a6c67e814f174b187c5ce827b17752e763548537091a3c0436f43038da6092c5ce8ba106ae0c0c511480b81aa1542181c99d0af62e945778c2f1a9612144058302974b2bbc6934b9d8da6092c5d28ba1173a2f0c6a48bdd17a712141a688c29787310c5e58bdf0c3e1aa4370885706961bfa5ded26320e52e766608cbf15de2e725d2c6d304962e846938d2515de2ef25d0cac1010205a439b91cb004e036c1f28543117d02562bd87ed0d5e2dcc04a8c029703143c3ea87c31a7d2dd61c792929587350c66c8d0f069a168a492cd4d158633da2d0c487091a347a286c61d04f50ade239846b01b502062868a2901020d5c15b850d09f70c8c4dc4081856e14342d08081056e14345b68329174232ec1a884fa81030adc28680811c160ca46588ca9197502060b48737004e375424183410a1a0adc4928e0b105e365c3e384a3024a065404081a9174a22fa492d32109da345a2d0c2f11249143615b850d0b420bc4525450d8b4214345ba82f127852aee19983dc95370cac5c0450d8b420adc178850d157514462f893070a2116865e18a9b0b420d5c5254bc395360ca42d089e09537168454d4bb58d6e1a645d8c58726e91f0619289b6896b1f0425a4afb95f639045e34b819702390457a450d8af61a7c2864b9b86522e6a2d0c2b709ee168241ac253100a17ca2d0c5a1106a0ada5d6c1e7155520d629585398a724b822d0c5a106ae168441a8abf17860ada558c7f125e520d62d082b7106a0d5c5458351211a2ac241ac2b702d20d5c1a0883509da13cc5ed483586ae2eb4657825302d220d25d6c253175920d69708837106a20148a88ded23fe0f4c29385208a1b07ac28645a18b420adc5b6832913bd2db63dc8169091e3c2c39b85230a8e0084013803507ee2db478345a1856e2ec42d0835106524c4465f4bb1856e05a46ea83410906094c5d68bb109da13cc5dd4bb186522e645cd853123f64a249d98858975b0d440f581691c52212c33a93a2974b149c8f64abf958205a455f8736973f330c1a68be0856f0adc5ba8a3896ff0bac35587fe957f05a401a8f0b091e151c2918abf23920fda5bac2b713520adc9d58a40966f07ac6674b31875a175a592c61308552bbe30f827a84ff0ca4577427b84f61bfc8fc8e4b103a200c32582790be509ee13d881d0fe22014921827f0be52bfe1948b988beb17d42f94ab186463082555c6c122be490a54dc2b7146129ae7518f0893cf324c6568b2507261214472c0792709206e93f881a856f239415b8a2891cb239415b8a2c91cb0adc4724915a4d6129a472d3ab133d22c630f8bad0dc1208e354848d0a6e39723dcc03115351d7e2bd885710b61fc43af88050e023c2414685f11aaa1932181c6af10950ade15b8a35056e0c0c3dc86d3143e2aac5d289f50c3e092c51b42b786060adc1ab87b910460d5c37f8857144614ac8f589bc90471b4c42588b10a5639445558823137e092c4d748b1916207ac4ce48b18af64e8a411c6ff10ae47aa3dcc2b716ea0c0c15b882311621ee44728d748f730adc1ab8303104622c471d87b9143e1b4c37f8aab10ae1b7c30f8af119d6092c6ad48b19162208e18182b71046152c48a8af1142d245636989151ca22aac5788a19049627ba48aca0f105a0f643fa86ff10ae0d5c36986a90a621b7c72b8a25049600645e98b3103ea080478490d9080a17b4145899c840307a410048e586ae1bfc42b852b166d208e0b48dd50d2e0d0412982b706060d5c37f885723f6208c5e88c2703d60bac48a482382d21bfc42b91fb23f2200c1a0825311ca3b1c2f983d30c3e22fc29391eb14d6478c61246af85d61abc3ff439f8a4e4a5a181c9e7173e0adc1cf86b306ae208c5ec93a106a207d4558852b06062f146378bb486070d44663857b072a341457d83d703d20e3c18185d921952ac61a88afe90470d445cf82b706ae1b4c1258b7f2736208c2958ab1178a30345fb4ab18a560d446958bc708ca2ac2411c82310162ef46f88d3096ff1b4c1258351173e0adc1ab8bef17622c1c1908b7e97630d445d88351134e30362788d6a97632bec5e38b7303d22ec25f7c3510a5626725d9c7a30fed2e7e15b839f16eb1acc34d816923523c2c24785270a8e148c6bd84d905f249045cf83f695fb4c6c212439f873e279e1a889a091630adc1ab8e3b1baa1a2434b849702d21cdc0138021068233bc09981a90d92020427188bf0a4e2f021cfc2b7073e152c4f38bb3116214ac1ab835117b200645f781e9181a2dd457e86ab17a5303629586a917a625d25f7c52b17de2eac5ba83d70d5643645e981f497df14ac3548bd303ea305486c4bd98d36186497c4bd39c82177c0d486cd09c62f0675686e2976722c44f382b70da6092c182852b06ae0d444d38bb316ea2ec63558bb097671aa45d8c61f0dbe) (q (ReplayFast.packedGroup 6 0x5742ba856d0cf60f8c0c683410e6e4d9c0139369063914ee29d89a5012a14ec4f3809509c60d7c29d85f50d761b143648da88d8b020404a84e306be17d435d853b0d8a0bc456082bb0dde255447e81a90eb11bbe80180948d8b138c3648cd88a770254362853b142d1b16362809506be17d435d90030f0a2cb2362c09506be17d435d84e30d9228322fac09506be2954362889b0dde17d473184e91fb11b1604a86c527562bfc2748b9a8d8b02541af8a55275643c43c286c519522f5252ac2f117411bbe04a84e323de0d7a1f1c4270dde0f8c8c84a1789ea26624f3c4f5141114ee27a853a925b13bc27a89fe851300ac144492589de3272381c7370e060d02489ca0d09ce286a473d06b1e8a0f0483448e593822336190898e8c3b094c30e482382d2148a3acc2b70ae91c0e01383d48d5f1aa43538d628c3b0f4c2fb45f59b0632a46b345f183d607a458545a186ee0eca284c57b0be10c0e1278851049102562fa83570bea16842848303012a244c52a83910eb1142604086d305061a5c34185090db5106638184a2860715ec04085f5012a1b4c411869705d21a0c17886db0606057428484190c3a1a7c545848724de0e4c1918b708c3b05742bd861d090e0d4434f91628c3b0d440f58323199e301220cc1bb0c8a0bc4466832b15f50c0e36980810bea208c34186db05e20ba434b81bb012a186420c861d0d5e121c2bd869f0605208e04085f503760254411864506ae23941918a9a91cb020414188cd11ce06ec34f8bad06462c42466c1bb0d3e2eb41918e41161d208e2fa8283012a0d5c30e88cd11ce208a466c357153a1872357c3230d5d187630e8ae491871a7c555428382d22e841414835890a2d1a411cffb17bd1abe7fd8c2e8beb025435785f48eb340148d146af812a311c04a86af06520252357cb990c3b1a7c0f58aaa8beb226c60045a1812a2b342d08a088b47187c78292e08b4314ec7fd8bc68a772bbc505450982d2148c4669249037639342a193be812b14ec04a43fd9792350c60f8d451a520d442bd83fd0c3e1bfc71688570a122ff220cc1690832148a29dc08105f237a40dd833d19dd0c0e1c8926e851300740998a7081cb187481b4095812a02ac520853b012a039405585a105122ee41c881eb0605168629d80e5012a02ac040850d17c233dc1a88b368a7702540558a0c8a1b150478540e5812a02ac0728abf0a1a350c5fc853b1b0514360728abf01020a44286847111ce0d5c13d451b84a617d2286c081157e06ec3dc923d0a4e33bc0a78a27090e2e0213dcd851862187c13d845925e60d363f891da84f748f42938bfd1562215a072cb6d141a03945fc8cd91786360a072cb6d141a039404084710c26143413d87851ad90c0e53591a284f7024c3c28cc317c207ac1c88f090fde1fe48a887651d8e4ac41468d7f16aa0ad43ac40e5941a2db413d8b6d141a1e140728d6d141a2db46c281eb0576187c1c8937884f7239c5f040e591ce330a055d2810101025613d809501560d3407283031ace343c6c18485072614dc25087bf23ba143c0a78282860702040dd857b0a360a241c98be10606353228dccf719da168429b86a90d5e0d5c60740e5810209ec04a80ab037605a4072434d84f602545064283810206ec072c7370682065c010909506d902ae07280ab050616841a6828915862fe21a6cbb919da2f6464d4283973e2492072cd1f179232ac1a680ab195234a2055c1690505025604086d31282186407281bb06ae390428d814f02d202ac04a84870b460e448d187bf23ba143c29b8a168b47121c14485a317560d4446145a3890e2f6a29dc3511ad9025604a8b430642306a04ac09516720c846084095891a14dc28780950fa902ae60980ab16a20c8461640ab8156313228dc08103762b0439b92d9004e03549df40e581ca0a0c0b4814f0a3628241c891a30f7e477429d8c1517a114ee24685370a1d146e65f8d4917ba2f4c69240e5850605a436989410c32039428d853b051232441a58d6c8a77327418f8c1127720c9c59c451b8506053c41140e581ca344c5e58ce903d631d2072c57b0da6250430c851b090a03949dc83910a76279a072c4850d52039492a8c050696168a072cc9301ca2ffa28dcc9f125a4ee461d4303890a07ac472428399e21cda13dcac101020a0c13d81bb17420c0c23886130ae2154406c844d08aa11442118427010211c4309866905b206ec2b8815d0cf6471c05480a323160e6c2f3803506ae146a181ca410606168441a80831a3d209e65091f88d5f1abc17587d5104e143c3e3814f17d6128a41ac6a9106a1d7e30f8a4286072e8469480ab1a9909ee520808104f60c0c28686130f0a11c43af931117a91d7e3c28ca901262e7c5f081eb0ebe06342b8855108aa19a415a92431b120a323afc34104a636fa181c613010205a418180270e6d09ee5d086c504f6336c5fd8bd91ad109ee30f827b0d5220d213dc27b17a91b166618b9f17c235346c282bb0d52187c0f5875f0dc114363098471084e006422686ee860705a452c83412396150c1ea42838da6020412587b906062e745d2814f0a1a2824243839109421f143df87f523ba143c2938537247a35945e884590b32121c25087c50e021b14141864e8a1b0c0c369824b0a192e9604081bb19dd14364738ba50d3a1ac469e88351776) (ReplayFast.packedGroup 6 0x28326edc4f3145529c60928a709b9b19ec340806900da13726dfc25506d936ce22a84d694e329c491d4da992ca04a44ff4cdb81e2336a288c3d70a210ce617682570671365e16682a69b2702841534bfb856a2fea28ac5d726460c4c34c438589821d821a3c3850a2a4b2a143c347050d361673d894c9b073d841e190ce92a300844a84bc7978e00da6bfc22f046235ce6b985989af70fb445f4d75871a3ffa6b8c48f15a535b602f806100ca3d1a67bccf721ae10d48674cf7886210fc86e41b18ab206c225accf1045a33da079c6a9096a1b8a024c04901e535ae0298e969ad30a4c1704d67a5e613d41fd4d65a37212148e942ef85de0cd26b1c4550c7d356e16d821516ab16145aa4d558c4248426a6c4710845352e0be81771f9d350e22283b49a7f083c1244d3d8bbe1b32695c56d020615ba694cd2902f605dc7f04d299fa605f48404d1f9a3e3ef268dcd1b1f69349680881792035347e80e81792025346e8068179202d344e7dd83bb1f792dee0f481e516f533c601f8cf09a1f089c5f04d0d867e36da682c3c320c5340e2dc821499fb09f415482be99ef4bdc15f4cf5a44e01ca678c22d00e5106e36d841b0cc2041423e4ced83d62fb252fc44314bd33a637686da99b70ab49148830858b073413c82c48c473ee47d986231f6d3366309860f1dc919f60cf867d248d334e04382a904f248aa665c2a9058d331e07f807c998b18444a04cc383aa084a660c119029132fe0258132997b03ec0e34cbb88960dfc0ad4cb58026005c42241ab93ba06ac4b24cb19db2091a657c615054132b61f685229953016c0fd4ca78c1a3992652c5870756174a56fc48509d22b7a5f6d1fd0cde38521c3c6930a3e148c1c38bec99471b3c30789409943187c1a69242993f11841c78c9d8c924a6c2c94c9b872213d41fd85989933376c2d34c978b0a173a649c8ef0c6a180a648c80110b5323e30d8182990f41cc9228eba97f715ec3fa880917f6165263ac05b160131be95f8e992332024c76744e589ca20545d391b8989b1fc43d586ff0b320c2c2534c479bb2111426b4c43811a040c9554c3b862236ca0c8c0ff00ce06420eec26d04d607743014c2f823244f249dc1a7127530b62ff863e984f01ac033801b004e0b640fd8246915b0b3c0fd48878f561e723f1c887115a1f8a60fc58517ed22b635e8502910f22b444347e381b2153c44387290fc622b661388a28fc72204034806d00d613b460f87e3225a43dc83b9009185a22b2614c3d30c05304e6098c2f0a7230a2609c8871852304c276888098630bb41a28336985f304c60f8886985b16948a94c299146304c4438c27983e1362610c3bd222d307e298888098271acc60988a2982b04a42544c138d76303e191886c980f149c29c4c0580d601a45ffc6950d0e0c7237ac2ed0de923ce1c888f297f717cc0f082530541199e30a82d30ccd2fe605882a697ef184470c4831855a20c20aac31102a91b2e35986ca96ab18345aa4bf3815a371a022c0e300892fbe30792d297d704440a4413d80c204f25f0c7530e1601cc003820497bf02147934bdd85a2036a365c4f90d952f6e082836c872f01641cb4bd9820646b25eac32b12fd2f4e050908897a3022c04884289797023404885229793051426e8abf09b52f1e4aa8a6a97871a24345812281e703cc0594bbb837639021bec28106f91abe34f86ae9773171c34c4bad8376066a5d5c487094d2e966e680da973f1ae42e94b9d836e0db2381cac30e052e6e0cd81970226015a475c05902651cfe39f88eb1ae12e668d483f7006d2e2e06980d908f52e06248838895d71aec66245f595d617d25b8c53123e50a1e12b828696db150409b4b558c661812524c6b714912d46046808f0681214e429826a960302445804b478da225545914b37a34a1484148c4470a9d059e0b382909647123c97a4b0b96161b6a086c10d0a412c7e30d9214962304640a34b0ba40a065a580c379006d2bfe1a8834517152bee16982a695cb0b4c13a82a092331b3c136891884bf17b412f4ad3870a0fd2561c4f716012b062388e96957f11441d84ab189623c9a52ac0f714a92a767c29103077a44121fbc49702ce0fdc5f6852287ef147428f83f702ce466a54dc6b912aa1a62549c4f715252a2e18e811d0d3129ae35d8a4894b309ac304495585e6255252ad3250cd1279e26484bf0d31255617a8036924b111c23d48fd80c641c2475c5311a99226e6458625190d1f5635d849305ea1a62377c3290ddd1ee63728f231afe14ac6c94759815a109a381cb23183d1bbe3778cab09e2332a377c4f5163d1b167128a1d0a6e2842352c4f1193117d656989ea822b045408b86988a77071c0c9450f8226065a239c52b18dd0ff605081968523125c28f42838c2239c213dc0a105a20a8a0aec92509d22772055c15d06ae02540ae80ab0102138c0dd856f0a4e15d4238845913ce13d44d88a0b0d4a063630f91c0815702540ae818d04f602ac6a18bf9072218aa13dc081012a138c0ae81bb0ade0634286857508e2149c235847301560a0c174868307fa4be413d841f090e065c0cd814f024a0e449b7850e8507020428687030522053c13d84870a1e23ac3ea418d8102138c0dd856f0aea11ac2a881690506065c341841f25f1057604a84e301020d7c1788ac10f72295429d861308e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c3a635c28104fa408a5f1c61118d52e26048808f26651a2e34586950b992d5e107824e96a3022c047921e961f403c4314ae1a496402a538cfdb20f605ec80a493981160074047802d03f20a7a467c17b1fb922be7a68d1e8dd31ba44578f2b04f23cba457c27d05023d62452c68b271d22860688938909f0bc45a8415383ee054c2e246e99e5a3d5c1428f768aff18544a0456f806612541fdc16d0a450e761fd92f085cb10ac213838b07a64ada15ec3e50a8614720dcd193017218120dac5d70ec2180a095c5430ae1049e67a81b482173b244628ecc80df0e4c978403d824e0af40dc803d06da0b9201ec127057a0c2401e806f02162f8c74a410b8cb604aa037c32b061204945ea812912ae066c3ca856f1b7100f6093832b057a049401e806f17aa07d409482970336255a037c03d024e0cac194832306120af4120839c807b00f4037812706560ca41918309057a06e472f8e8f1d16233c07393631c86042c3858cc109861d24748857d8ab206840d9439d807a39dc74a88cf26c608cc72c87071d5e49c43d68ec3051e074c7654127857a049418488af0336213c76c839d024e3a2c14b81f504823c421cec125115e066c6dc829703ea04ae1208dd6824f0af434d83070612283409288af0336213c57080f7032a053c4518a3914e206e409385f5119a2d5c1ab89d701b630c43c087ed0f86490c520812b1cf2165a095c69b1472283436c838b072627f41f38422824f03bc1e3869b141a04ac10e80730e0e0ad409288af0336024c09388a1114a28e41ce86e90afe2c3c4d48ebf052e0e54740439d856a066c049869b14720dbc2be8b0f13523afc14b80a7073a3a02587c28d1b12165a570ce5f052e07d41208e76909f0af434d8a0d0256286c0dc836d0bea29bc427821d061e2e246d98b0f00e61c1c3918ae11b6a39cc7378e27098e0f047344db58d360d9c76b8ed31c62130c2b88edb0ab228c26d9cdb506ce37125c4c125115e3b640cd48af8d3637a4437c12912e5213e34d89ea857b0af434d8a0d057a1a6c51c8309060e3c3a085cdb9021638aa22bd15f0b2d0af615e81b905cb0c1c1848bed1bf90af617281b9057a0c8c1b1869b1c16213c0ba81bb0a0a115c76b8f1700fa3b64428823d1bea3a3c4578ea8909f26c4094895a88af1a6c2828f0d1dae374402f823110de26dc90a853908b6115a15eca71057a0b941b181b90cf61a6c3408e0b1c5206ec2828f0d1dae373478b80f101b6213c6e8823117121c3437d88311e36114c6d9484f861e01f476c8851047a37d4747884f1d5138a60dc9305060e0c245f64e1987ce180a705c3630d3603740de80fb0a0a3c3476b8dd104622e2438686fb106248526dfc20f0bc131be2eb85e0857b0b940dc86d91b7e3c3476b8e0b057a2c7c33442bd81e236fc0dc867b0d061a6c2f485e1043a166c637830f041e3aa418e82ab04120524938801f0e0e0af45c48dd09c1736fc0dc8f169b7f1a6c2804d2ba2be3aea22bc53519b50b9622b82e51a55042e5c4810b249e04fa695c3090d3628e450683911e223a54776865b00b6375c4628d2a88af0b9418484570cb63a5222bc32b064606e417284571e2e3c446eb80eb17121c1c3918ae11c7a131c695c3c11df9115e17281b90d3636a422b81bb09fe3c5a172c2e506d6115a637c3231365115e34d8a1b06522772172c1b91a56090411d8dbf020219ec341869b06d629bc0e381bf063a159c2638a710cf61a0c34d8a6f063a35f433f86d908ae178417285d7089e1d641ca830918dd115e32c835d08ae00641f3839506122f8c74583c71d0136fe1848e8e9a571a6c1b585f498df2f8c74283bd1d012f8e9978db896af1a6c4bb832b13812c3e07580e91da52b86085813e94af016c52b839a8f1b1e345f181e516ad241e20792c30b3115be14b81f489370cac58741b983721a6c24d8a0d093e0c1c34d8a39126e263a24dc1b909ea2f521cfc32b13090aee195898683730494538839f0ade127c24d84f50d362b8434d8a1b1146138c51881b91c320aec4838e330ae9241e23883951dda195c77842bb8d360aec4f5834b18de15d422c890698df1a6c4518e191c65241e34d8575033611c404992bf13f90aee30d8e190d36228c33f86d905b2399433485db08ee0f5451e86050c4a29020dcc69b09c6286c5188a390cfe1b645218c4d103a215c483861b0c3e290430181b90c9e0aec4f58bad037615d420ac41501f2110c23e42bb856a1a6c51c86d906960aec8cc89a903c20a9c63780ad13f906e636c861b0cfe1a6c451861f1482181422c856d0aea15140dc83d4920f1a6c51c864908b215b42ba852703761b7c4f5866f069641fa2b7c56f0d3613dc506456f89c6241c2b78a02920f3734491456f873e29c4271869b141a0ca44ed81bb0aea36fc2b745cf837615ba1cfce29025237a41cf84d789ee280a1cfcda91c5204a46f48353120e4c0453884e30cf61a0c728820f063a135c34f839e89af19fc33d85db1c16173c23b8b6a873f19ec340839f09ae15b469583ad056e11f2728cda91c5204a46f49301260a138c5038a7106120ca44ed8e51190e282a728ce191c8206f406d4e298d364e0a483c69b1c5204a44834e3b8b3e164a714c90f1bd1389638380729c331514237856c9c17373436c856d0aea19b42a28f1e9be307ac51c4de98d36) (q (ReplayFast.packedGroup 6 0x3f02078c0f100ef03ec033807683033efc0a1c09101b503c60788fb5047a16f476f40f188961114228842d00ce03ec48e8fc901e23bac7dc40f1856603ec8bd8fb3039607fc0318fbf01123f147e0822501e2191c3aa8fbb0806050c101874f0eae4a0c1fc87bd257206042969188923b4dac229802f01b5050e18780fb1f6a0c445a98fac8023003c0088142916f021c0e7891d26823ecc10e8227116e3c927cfd1831e493e3e1e58f249f1b067c7c2c3171f593dee0e682af044608127abc0dd01fa3c940808fb11eae3ed40cf803f01aa377c6ee8f851f7a3dec10a821b043a0c3c03987070e4605041898319095634027c2c0fd1e4a04147c1c3c11f813dee01a80d507613d5e0cf82af019d235e0a38fac82e30aa413c84b511ae05c2754c4431f82356e7e3823d1dad332e25584b11d511cae6ef8ddd0062047c395869914d61adc10d472b821200cc018808d095601ac6ef8ddd0b82085410d821d061e3d5c7db813f0e561bec6d58fbd211641645a7932501ba19146ad8fb919963dde7d88f759db63bfa7abc31303aa0cfc13a85fd164629ac9064f458e463d141878f4d862e05047d64f458ea23cd62dc8fc695e717fc267c5230aa10e0e19f851706c2377c6ee831306320e0c34c85c3157d0d0e19f851700da11441ea80dd1bbe37741a18fb901fa3c942678917819e3ed2267c76d059a330c8c986b90626170c34c4343867e145c22883d51bbe37741a18fbf0ec2146457984cf241a18048f343439e6a0cfc28b845107aa03740308ddf1bba0224217931d06660d0c7e188df09823eec20183af06e60f7401a83598bd609d21a1c0dd00c210bc04483a10e920cfc047855b068606cc0ba83631f0e245c1ac801f0066161454d4f3580c23a7455f8ed51f7e00cc7e18f8702ea0d0a797c4ab05663cbc7e3875b27223eca797c75323420c440a04f2d802a081273bc04d1ced3cae2de8edf07613c9e2cd86410cb23f1a790c06701fa036a78ec30f062e1e6c7d64f1b87820f0c7e085651f85188e2f586228bdf0aac1578fb90bde3eda788c4490aca153a77ac37b1de93c360358ddf1bba33c40398fb300720744020803706f63eea665c3671995122e032842f011203bc1dc83bf1e023eec7e18fc500fe3ee46818f070f1e122a783c19f033a3eb47d784c319813a563798fb2891710bc04486f31f66122c7de8edb1d2a3ec2245ced50b3616f42454e958de63ecc21780890ece3a54782d3371da53a56681821d047a3a547da8fc906ce2474163859b0c8a2d3a780c0891f8e0ee47dd807f1f72340c76d8fb101de10c403281a10f1e3c0406a93389a070aa415582ad1f6e3ed47e481d5047a340a780cedb1f62068404483b91f763f1c03f8fb9009e03bc218876700f61bcc10e823d1d2a3ecc7da8fc903960d9c1559341058e166c32286409dfb03541dc93391f753bc61b381b29d53052c7d640bb845602ea718c43d1d523f1205dc0bb1f6a38c41e18f249c630efc7e083bb1f76484c087c23d1f8d02ee1558311270e1d4c93891a10e0e043c718813f02823ebc7d880050176069c04680731f8a3b6c79281911f813b867758ee11f713bae12293649dc303ec77091711bf63a547e04ee181f64ce47dd8ee1009a3ecc3cc8fb5047a01f23ccc21f0b6a16943cc922f26753b969978fb89dc312ac7708fad01f6052400f91711bf63f0474a82451f713b8625584af09623f0c7e2856709f93b6e1e083b91e4a1d547dd4e959d2a3b5e1e08f24868f09a400c844d068d3b4e1dc8fba9d9f0dcc7148fba9d9b021c8234ec78342067c7e28fad088e1594261854e835b2f843a480cf035a3eb40ba8ec7010e02147db8faf02323e1a763c78f108a1c1c00393629d87021c0448fb71f7e110c1ea4e258412210c93880031c493ade10f82271f8e3ecc7928eaf0eb63f02757cfc707821bcc7924a5f8822297a756c44700ce03fc1ea905901223f1c32b8c6d08fa183c31f4ea9886e10c47df8fc101220642753c4111f750cee1558063108a45cc13081c9039e1f7c13b8fb70c623b2c13585eb06761cda0aac1551f5930be0d4819f033a3eb47d7819b185d3a6e6ef8ddd0db53a5e1168fb29d2b0ab4323821d01e208f41218fb51f66169499d83b925063eec3b58755058e0d9c7d84e91829a051c261801f1f860efc1e18fc11d0f45c47924e81886210fc7e08fc920b24c3c23a8dc29cf3196c73bc2211f6516d62d28371087e0e9a2d7c5b50b5d39ce050819a9ce339c47c683c1222939c61dc83bd1f3d2b9e57384d789ea135a3dcc6e10d3e1ee2262d025206a09e481f44bd898a12f434c4e698996133c9014e619cc20862731c0e7035939869ac82509cbf135434c4e5d933204a44ac4e598b923c525c2c34b06a20d145c24e57868a0d2c4e14e5193fa0ca44ec4e438806412a71ece3d20ba10147e04e3d880e10047df4e31833e12bc0a04e2b92fe04a44ab4e29809e37ea713c2cf05a6382e34d85f49beb0b3c16a807c992f18cc64b4de9a16208bc7ba4dd78d2a17f49b64dd18a9a043406d4db5823e05b26d9c0fd26712d461e083b91f1d22b664488ad16a13626048808f1631347e231856291c30d141a888e09913022c0478c88915b007401688ad03f10b1607882c490f30ca443c4cf58116023c460410d8da2035c048808d02192c3e045808d0326) (ReplayFast.packedGroup 6 0x8e47d98f25007e22d21a3c0c70186377c6ee83471f7e132c1bd8fc8899700cc0188efb0b9217ec17a84ca86f700ac01283471f7e112c06d80c300620ab47dc837b04260b5c1af437b868e3efc22580c705623edc30080331bbe377417a8efc868f031c061803107a60d1c17a831706f61cac7e482b1055a3edc7dc826b0c22180c05c8fc68e573eb401985c91dd6124c3958122899729ac775437b865e0d1c18780c30192042418b8fad06f63c94923872524ca132c22984511f923f1415885c51f6e189e19f8fae8997030c019802b09963f242e483b086f70d1c061831705ea00cc015837b1f823ab42228fb7067e048c24983ae86f70d1c061831905ea00cc1bd8fc90b9236aa1bdc0c3055a0dec7dc4347818600c45ef821a818f030c01880c71f920ab47dc83470bdf3f6410943478186031c7e482b11f6e247c19f8faf006600ac012801f05ee0cbc084830f062e3eb40918497068e3ef490591af1f8a3efc2e28731254e1e6a1a3c0330056009400f80c3018e3f241588fb7123e0bdc19f83170246125c1ab82ad1f724d9c2f78fbf25960d1c06a8ea905cd17be019802b004a007c06180c71f920ac47db891f05ee0cfc18b81230926125c7d6830f1f5e0ab47dc9367052604241e985ef1f8a09542138fc1077246dc7dd45ef8a1612c440686271a91031e063844908a611542278fc11f7a17067e28fbf07823b7a063c0c3004a00ac01880db018e09d47db82a91f723cd431e82db0429031e0158025018600cc00f8ddf1bba0bdc063864302a717045dc40c780660cbc0618109023a125c09084931f5a4b2c7d78fbf0c86166c2e48fbd02a615447e240c3804a00ac0188fb505660aac1578fc91f723edc06180c704de054431f40c79f6a0abc7db80c7067e00cc0158025003e0bdc06182b31f9200c46ef8ddd0bfa17bc7e286f109262a1426981228de32bcc24b85508bdf3ed41578fb705663f242ff8fbf0bd6031c19f8faf065e0aac7dc802b0186009478f8fb10bde3f0406680c9021200cc2ac850b0b8a1cd419987e107c214fc1ba84ab125e3ef2063cfb505563ee401580c3004a036c1578fb7006209ac168835c818700947da85ef1f820abc7db82ab1f720acc7e480bd021200c46ef8ddd08aa3f14061836124e60d7413a830f05ea3ec41b185fd0ab22a2c18d867d1f59030e1598fc9089e3efc2298fbd06ea11547e280250bde3f041578fb705563ee406680c701860424019801f00560cbc17b833f1f5e142c2e287310e6a0ccc1f085eb26fe3ecc0e586f1007e3b7e7808f248bdf0acc7e484490bdd3ab676f82af1f69076622785fb21c9075e7568ddf1bba075c0ec84bd1f8600d401083b101aa0f2c792823d1bf53ab601a83b28e273ec40cf8713248d0dee6ef8ddd078e3eec1bd83c107963ef47e38fc3017216f425e83b29d2b0f2c7e1457d820a4d12130c3631fbe0dac7d881a124d215f20e4cfb70392097e158825e828701dc7d8848b1f7e113404881431f7203f495d86591f6a16947e441438b36050c130822b1f6509868b682251f69050e03b8fb11e0e3a5468186450b3601dc7d8848b1f7e10c47ef806500ce050c1308fb71d5a3f242d28fb5047a464a756c5ff2649050e2268142929f057c7de80771f62111c07f894f1f863c1c2b2847f1f8e1d6c3318fb31f7208ac03b8fb10cc63ee407686571f920ab421f875b1f66191407f806500ce0f547db8261810e09e4130494f9f8e057c7de894f1f7201fc1a1494f8eb63ecc07f844702be3ef44a79213043a08f47da8ead00ee3ec40e5806723e24a0c3b58d139fba2afe1ea8fb6929f057c689434387763eea0afc34300463f1c8b8802302be3ee41bf8fbf01120ddc7dd8fc1085e253c1e28fc2929f340c03b8fb101da3b5478385b70b7a3f247da864700c61e3c1b38225129d0d0e55f83431cef3ed45efc5bd1f8d132e1569004868711441d784d11f5a132c2558abf00ee3ec40338ddf1bba3ffc7e090031fbe3f1c2d885b710823f241598bdf06863ebc73b808d067a2a6c1b050059e423ee21a1cabf0b3611441d784ab09a23eb40cf8fdf1d9a2f7c7db83431f5d400e7ff8fc1086a3ff47e44fff88a20ebc2688f2f1d5b3ab47e44f2f80ee3ec47d6819f1e5d3ff69b58fc69fbf03ac0778fde9fef166c3204ff5887a3ef422084391f923efc1bf936a9fe70a3c1394ff183b609d27f2c0ed01d23f7e7d880771e493f76154827910553f6e11b8fc69fb308ec7e34fd39f7645dc7de4fd1876a3ef27e7c5bd04293c9e21f8fc89bef04f46fb808700263edc1d3859b23253bf653583ae96972d2c7dd4eeb88a6056a770c2b11f920aa47dc8f351ead3b7e15482b11f723f24082844925753b4e1178fb29afb04046be457d81d615f25a9c3c11f7922868ba8207878e3eea0c8cfc704763ee2078ced300ee3ec40cf81911f6a081c3a991a1028212ac25880f0840f072c8f89387040e3f2415584491e4e3ee20c8c10f01fe01dc7d8819f1142484c6fd81911f7600847e28371042a12c42cd8b529da701dc7d8819f043a088411588a11f8e3ed47dc807f01fa4d0c6fd8fbb1c620c3c0108371042a166c3de8fc103223f142588b53a1ea05023dec07f1da503c67e28565052102ee25780ba80ef3f1c07880771f791d56011918280ef3b847e4807708923bf47e0452d9db6))) (q (ReplayFast.packedGroup 6 0x84c7e28fbf061e203208ecbc30d1617343498122818704740618e7682b711147e04153817a0c447d640c3817a3eb418880c2827f08a47da411d81860c3c05e8fad0062086c08cc3111f69030e06184511f8a02f47d6842d034e11147e08fdf021202ec2258fbf011237e2061c01f01863f04743811d1f723f9401983b10b360ebc05d81192342343c73b411d81863f040158270818700cc1d780c31f8a13047e1815f1f1d046e7e284c11d29030e7ef80330762166c1d78493095602f47d680bb0212377c6ee81a70866365404280111f5e3ed408f80c2823302f47d68109095604fa063c45108963f142858fbe817b04647d78033018e0ccc7de80bd034a2ab47e240bd8056009406380db02363ec477f81d91f9235f47dc8647086a0d6406e80bd1f6a04647d78085023a0cea08dc1d91f92054c08d411d86663ef4063803316d1046e08c8faf033a031c1998fbd00662da405e8fb500c604647d78085017600ac01280c701b603741d0873306663ef418d8fbf06b2047408d81090066377c6ee88431d9a0c3c7db8361065e058c28392cb0c021a6426a8fc70b76056a199c1d91f920d640158025018e036c06e80bd1f6a018c08c8faf010a02ec08485a5087e3dd47d8819d074214944218de7108a1ccc7e2830f002e0e9c29b890b02c50c6e0ec8fc9087600ac01280c701b6037405e8fb500c604647d78085023602ec084831b1f7a0ccc0a291b306c23f1419781a50f521712199c31b1f7a07647e4843b07a60d640158025018e036c06e80bd1f6a04647d7811d01760424019815b0b36100c2678fc4863707647e480bd1f6a16942e041d986b200ac01280c701b6037405e8fb500c604647d78085023a046c05d80331bbe37742e585eb0ba23efc2df831b03b21a642fe8dd71f6e0c3c0a281cf0f5a1d3c941881307f24ae4131815907310c6e06385bf0c8219146ee8ddf0232046c08e85cb0ba23efc1ac802b004a036c06e8faf0176042418d833306c20d7c1978363239e3ee4163876924ca17147e284d30de116fe6ee8ddf0232046c08e85cb0ba23efc2cd85bf0b823ef22e8c5fb0bfe0ccc34c45cb818e047408d8ddf1bba190c2d78fc68b830d640158025018e036c06e80bd1f6a04647d780bb021210dc2018fc50a4a06747bb4525810a210c1878e908807018c04281a510860e84187873306c20cbc2e243998bd616141f08eeb06ea3ef21acc0c7023a046c0198ddf1bba3f1c1ac88411f790d6601580c7017a3ed475b8fb91e420dca199c31b26d9031e05e8fb506b2031c1cc8fbc847f17047e040c786b2087405e8fb50806031c7db842d01aa018c08c8faf010a02ec228844b08a63f147df8fc9034a142c98e8333047e3b3c1b9c2291e490d6605e8fb50806031c7db842d00c604647d7808501760dcc7de84510896114c7e28fbf1f92069428585ed263a0ccc1ac43738a4a3f0400f83728a4b100c0638fb7085a035405e8fb502323ebc05d802b088a2dac2238fbd1f923f142d281a51d99100e05e8119023a3f7c1a38fc1088a111c2218fbd0a4a100c79280e901ce3ee47d8836b0e22170e1e18fc288073ebc7ef8fc108863efc2238fc50a1611147e480771f6203b47dc84030afa1742201cfb51fbe3f042228fbd0b4a28821ccceb71f7208a473c8f24818f04647d780c7034a06747e28fb108a2111c2968fbc818f007c063844b08863ef47e0837381aa0e62063c1191f5e021405d842d017a3ed403183a10e664c7419980c701aa042400f80311f7e0dcc13a832f0b8a3f1422884471f7a3f041ccc3c11f3d0dce7df8fc9085a021405d8063263a0ccc8b987df0bd60d642858fc508a2111c7de8fc10b4a0dd4318846107b90d662168033003e0f841ef837307fe0e647dd40c7885a0424018845308aa113c7de8fc51f7e142c2e28375018d07666ef8ddd06b23f1421e84391f7a3efc77581d91cbd0d666ef8ddd06b23ef42188fc1080610dc7df44038c8211d423b930f0d32134c2a7435989a23baa1a3c025005603747ef80db08923f0211cc65b1e49054e08d81190066110421a843f1f8a3f047de91b30f2102f618b80bc81e33b6c7d840bd823a046c0188ddf1bba086c05e8fbd0187170c2e58698817b047408d80310436084c08c8faf017602f40878f2501e2030c0d28fc5088e3e0a078c0e90321031e1f0832f06b1030e6ee8ddf02a6043c7928fc9087e019410e8085018502f60188213017a043c79240bd8056009406d80dd1bba377c08e811b0062086c0a98fc9087e0194109821d02323ebc04280bb017a030e779803f1f8e08dc7d940bd8056009406d819d1f620f0477f40bb84723f2401880c301763cd410d40bb84723f240618f3505ea0c3c11c8fc9068e3ef406385eb0186033405e8033003e00c46ef8ddd042a08747ec8fb905523edc2fe85ff062e0c6434c8fbf1f5a04841ba8faf0e563c9411a8fb31e3a02ec3928fc307f203c41cd83dd08063f02395c8b5007e0dee7d9916d1f8d08e606380c30062186c15882ad1f6e3ee411c85ef06f6132e7ec821486f7374c107860d0c2235a41ab826a84730ab47dc80c3006217bc06382b11f6e18041568fb90c360d1c7de80c3017a00c46ef8ddd061e0bd418b83190d323eb424b81211f5e08e42e6837b1e4a15f43de8fc086f70ef47dd916f1f0508e610a918f043a) (q (ReplayFast.packedGroup 6 0x3c940c8c3c31f7905561128fc30cae11240d2819106ce3ec403b8154834b3fdc3974191844a0aac7f292830ed60afc13c8fb30eb6055679283c907863eec7de812186ee4daa031c657089211fc23e8fb90aca15ac7e28fb11fea06841b381211f6a018c2cd81550c7a496c06d415580ce01a40a9c1551e4904867dc8fe500d616e497e83d5046e18f410e862280c70d9c7f280630556089445b81ad1f6e3c94047806701b503c67e384491bbe3774078857d0b6e3c947de83bd0213106c7dd40f19f8e112459040cd8022317a061c0c3077a3ef2061cfcf1f8d02fe1b591d8817b48347d74017820a46b2009cf25017e032c06680170176095400940bb802200b400e802f01223efc7e384371f7a16dc99a401780d6245a009cfb91f623c9400b8fb5085a377c6ee80bb0a9e004c9b08fbf086e3ef42e484c11cd2086c10a86411f864ee45734013885a153c25580bf00223bdc7d78013065e20841b091a106260c6438582311e1902ee79285651bde2d3c2e485b91a0a3ef200bc0bf019603340674013819610b42a782c90956141c73f8820802300ac012803301863ef400b8faf002210b421e843708623f147df8fc10a320fd415b93608023005c7d780bd1f5a02ec0848025005600447e2815301e23f240d2845501b6004c7e08eff0dee3ec48998fb8802700447e280f11f9206940098153017a3eb405d810902423ec40cf876e81e300447e280171f5e030c7de801f004a06447dc86f71f8203c410e83c10d1e3c92090c0c31db63ef2078c0111f8a009400b8faf03223ee437b8fc101863ef40908fb50b4a004c0a980bd1f5a02ec08e819f01e106460618fbd02423ed42d280111f8a004c0a980bd1f5a02ec012802b1d6e064408e415380223f1400980c31f7a02f47d680111f8a009401581530323067c7d88dd90a59054e05e8fad02423ed418880bd1f5a12ac05d810902a63f240d28df882a704847da80111f8a005c7d780c31f7a02f47d68061017600942d281532572210c9418eb704163ee40e586f71f663f041e0823882a700447e280171f5e009401580891f7e113428c880b01b504860a98f25002e3ebc0908033003e009401580311bbe37740878213042a2a6c2d98fc682a7030c7de83c100223f1400980171f5e030c7de80bd1f5a018405d81090066009401580311f8237642238fb101b6067c07f8f2502a612ac2578fc30aca152428385191f7e02241ba92df0f4a0fe4020803f07b63eec7d983ff175d054e0088fc5002e3ebc0618fbd017a3eb405d81090ede02241de8fbf1f7614648b74013804a00ac06e8fdf01b6111c7e04011806200447da8013061e084c0a98fe50321054e00b8faf00260c3c39e8fb7010e0bda009c0111f6a02f47d681a701863ef425880171f5e048408f80bb021200c46ef8ddd12761cb497181531b2a021c04480131f6e3efc1d3833f0b36247c10d860106321a620a9c0311fca09c47dc859b099500460a980c31f7a0c6c7e485a5017a3eb40d384b10176042413880111b290c6e0d2834705ef02f47d681a701863ef425880bb02121dba0d2c031010e02247db8fbf034a08fe2ff827483b3169475b811c834b005c3134143834e033a08ecde7196a0e9a00bc0c31f7a02f47d68061017602140d1811d1f6a0cec7dc81431fca166c0d28fc5096210f498e92e3074e005c1b888451f76087411393371e490696015833b1f72009411f80db02860c6c7e4811d1f6a02f40a78bc301863ef47d68033003e069421b84311c623efc7e08eff1e4a3a047d885d31032195c1878c2d06650696015833b1f7200947f2823f01b602f47d681a3010a053c03080bb021200cc00f92df24ca07641878361065e0bdc0b181230a0e06920ecc33b1f723f940ec433b86363f2408e8fb5017a3eb40d180bb00560d1c11f8f21019e3c9211fc31b1f92030c7de844f08aa112411f4143817a3eb408e8fb50622050a199c36105ee4db20a1cfb9023a3ed40618fbd017a3eb4012802b028610b42188e3101b63bfc79288191f61050e7dc8fe506363f2408e8fb5017a3eb40d18085029e030c7de806101760424012802b22e6365491784ab096212bc7e28fc308aa41645a793251e2218348b086f11f82041c7db866d02864c5a18dc0c31f7a04747da85a5017a3eb418d831104e10c6e05e8fad023a3ed418880c31f7a10fc0ec427181863ef405e8fad0212009401580dd1fbe036c7e0844708863f144068fbe823b00c408e82711fca132c7dc4271810a02f47d681a3017601840a7811d04e20e848d080c31f7a0424018821b042a0c3c17a8d5b1b2a24ec0918fc1095612bc7e284971f86111c2b2854884e3030c7de80bd004a00ac018842d087a3f1410d80db05ea048c24b81a58926202a08ec14f01863ef405e8025005600c40d2811d04260c3c17a8123092e124c0ec842d087a036c4058fc483b302f47d681a3010a02ec0848df8823b07647dc814f034a02f47d681a3010a030c7de806101763cd47e4811d021e10fc11b8f250f1e3ecc3838cf083b300c42f78085017a3eb40d180bb029e069403080c31f7a07647e084310742468478e41d9829e069404280c31f7a02f47d680bb004a00ac082825501b63f142168ab0834b166c0618fbd017a3eb40848025005600c406e8fdf1fca0d1c06d8fc11f72047422384430476) (ReplayFast.packedGroup 6 0xf2c18782391f863a747df80892532056a066c5bd08a604ea03bcfb91f8e033403b8fc102123ed42de820a8213003c79282291f720334036810f02123ecc0e48fb70e5e1d3c4098207030204247d981c91f6e3ee4087872f0e9e204c103815f019a01b47e383d301b623642d885b70c163f242f688da840f073c157808702be01dc7e08fb9019a003c792805f085a114422584531f8a3efc7e4825f04c24ba20e4c0771f823ee47e3800f1e4a062c103410980ee3f047dc80cd00da043c00781091e49057e03b8fc11f720334036810f1f8e003c792821d048208ec7d98fb50213042438392711ef64cec7db8fc908a60f52084c00f1e4a3f7c97d40779f720334036810f1f8e003c7928ddf1bba018c33184451f920f5423f8fb70562057c7da81cf00ee087412082051f6649c401f870726c63ec42b58fc30792042203bcfc7019a11140af8fb500ee4bfa0afc23b0b7a4bf203bcfc70cc603342228ddd1bbe09c40318fc900da0f547db82b1021e0b8c0e7800f1e4a087412082051f6649c401f870726c601da066c10f1f8e003c7928ddf1bba3ef4066815f00c6198c7e482551f6a0acc138827305c63ecc10e803f039608140e492711f621c1c9b14271a2b211f212ac15f00c63f240668fc700d608ec97e92bb07aa2e240488fb71f7e17b444e4217882211f20e4c00f1e4a0f0c23f856b1f85057e0a38fc08287003c1b940cd821e3ef40a1800f1e4a03340af822f03ea3eca0afc00f1e4a3a6c14c8ed2819b3ef40078f251f06043c0a1842d01b2035c7e380630cc609542218fc905c63f147df82770cc603347da815f1f663fcc7db85ed102d03361ba80cd074e1e4c3cb88132342072418782391e9907261098cc30391033625880cc82bf09dc6ef933b03961d3c40985e904be25041498fb68287036406b8fc7001e3c9410e824104763ecc7da81431f924cec3ab92e307823f0412a84431f8a3efc0fb9155019b03347d64143801e057c792410f801e3c940878fb502863ef40edc5a51f92057e0318f8282873f1c2cd81431f82198c2228d4308fe4a042f04143801e3c940878fb50b363f7c0af845108a63f147e482b3078e3eec1bb83b307963f0c26381431f59057e0078f250b3622820add33d1f5904ee03680db005e0ec2087c59b1f8e08ec087813b1f81043e2cd8fc704764bf408781479f7a04f60078ed6821f082c0ad407786d63ec2032c2790585003e0078fc680c3004418b8146801f01dc7d880651f5a01840cf813d1f823f7c087821d048a08f41218fb91f6a3ecc681836706224e1c3a99283245e46843a4876b248e0bdc163800f08ba45ca087c10f1f92057c7de936b004601ea0afc13d1e0a3f02087c1551f72057c7de813d1f82043c7da8eb704e1057e09e8fc1086a05547dc8d031fbe01dc7d880651f5a067c030836702be3f142ac82f70e961d0c37d878f1062021c00782251f6e19f47da830f1985055607e807c827b3b940318fc900ca3eb403b8fb101fe253c7e284410eb63ecc0cf806100ce3f94681813d02aa08f47da8311270e4a0c76192b882ab018c7e4806501fe37ec01187911e56055209ecd031fca018c7e480651f5a01dc7d8894f1f8a11040cf8fbd22e212c4010804f027a3eec2da83711f6a0e9c11e859b1bee0c3c10b4065834a12ac0328fc10eb6018c7d98fc903b63f0c263932f198e15a47de8fb9047a3eec3cc8fb483b701947e080ff129e3f140ed875b1f6601dc7d880670aae0c6c222857d1f7208ac17b874b0df6344a18dc0651f823ef48b8804f06850bde7f28ef083b701dc7d881a1129e3f12032c1a500ee3ec403281a11f8a13447de848b185e3efa032c0651dc90696008814880cb069468180771f6201947de83671f623f7c22c80110292131c2688fc50ae610cc444888524cd019603b8fb109163efc00883b91f76019c0278b01086201947ef8ddf1bba0d9c1df8fc30de64cdc0a48fb3043a132425f8cd303b63eda0d2c0771f6200442ac855b034909c67de80771f62043c7da8eaf0b4a3ecc99d92830ed609c2087c10f1e0909c61b388308473069c7c2420b9f8e08ec0eb8fce83fb3b5474a41b39f6e3ee415480871f1a0c3c7f28011062e0c6418981fd1f5a4a641b381b31e1a219c1078896836710b418787070e161c8c3a48141036612ac2a9852f0a9e3f120fec36704623e340d4830f1fca004418b831906263eb48f286fb03fa3edc5878f0d0e0e1c2c39187490f36398c8a68fae83fb166c7ee837a835b06b47ec8218835b463c7d98fc70476464c7db8f571f0906967e192e71f8906461e183c91fa505567978fb481e33edc7c38fae80c703c47dc8fc70cae112422c806301a2034c77f80ff1f623c940d68fb502aa06947d681911f6e082c0fe81a11f8a130c78841fd855608c41b38fe50c3607f47dd804126c61a4438686fb058e0d4c91641fd85563f9418781fd1f66074c118801100b62c0401b8fbf06ee3ef421b8ff71c49082e7dc8fb11e4a3ed40d28fad0022051a0c8c0f11f7211647e380631dfe3ec407f8f250892195c0d68fb5034a3eb40aa82ab0462017c7f28190834b0c4440c4191810e004497381471f8a0c3c7fa81a12539055603180ff1f86112432b8f250c8216dc0c840639f72195c2248063034a036c0478fb702aa3ed40d6c5b90c8106967e1806700da)))) (q (q (ReplayFast.packedGroup 6 0x3c79280c70012041c7dc8003017a3ef406e807300ee00147dd917726e6166c2558d0f2342208202fc003017a3ef402f80c11f65017e0078f25018e3ee4031800901ba33c438391b1019a017c7db40cd80c6000c05e8fbd17be1d4205dc0c71f72000c0078f2501763a5a063c003019600547d6800901ba003c79281051f82030e063891680c7000c05e8fbd061e018c7da80c3086a10bc7e48fbf06fe3ff2061c0151f5a00240078f251f823bfc0828fb110323ee2031c30f017a3ef406580151f5a002406e800f1e4a030c7d980c71f823bfc0828fb11f7208b4678806303661c1c77b8723028212ac0668e591f91033605e8fbd08820e0c7e240c7817a3ef40078f25086610d47e28fc90b9207f2061c0bd1f7a03069988fc6817b00547d68009001e10c421f843d1f823bfc009cfc900263f1205dc1d1043a08547e393310b723c9c7de40618012074410e82150d72034c068800f1e4a00446ef8ddd000f0c4c03040038012034c068800f1e4a00446ef8ddd00063ed4003821d01120c4c18c822f1f660744030c06101863eea044c21d0012003c792821924323ecc1168fb91f8e04142de8b531f81001e060800680bf07340b8400780063ed400380151f5a002406e800f1e4a017c7798005007e37e47d9830f0111001e6ef8ddd010e02147db8faf03aa0cfc7658deb123d000e0a180151f5a002406e800f1e4a017c05d8fb9017a0d8c00187070e161c3406387490df63ec415f819f1cc61e3c1aa8085030d000e0a1800901ba003c79280730182000c00340c7a4e21c8c00a8fad0012003c7928011036e30ec55780f0817b050c05e80070183002400a8fad033e3ec477f81a71f8a003c79283c71f763b6c1e58fbd11be3f0a003c0bb1f72050c00a8fad0012037406a800f1e4a017c95c8ef311fa4a0c00384ab040a0e942cd8fd0817b00547d6800901ba003c7928087010a03047db8faf2252494205dc0151f5a002406e800f1e4a04047d8819f019d02260e88fdb042501de0078f250082002406e800f00e63c92031d247249e33c2030c1d11de900560048015020a3f040d2800f1e4a0f2c7e184c716a500560d280151f7a131c7e18fb900c23ed4155800f1e4a089c00480dd07963f0403181910e92166c5f04063834a00547de84d11f8a131c7e18fb90012040c7d881a10aae0bda00ac00f1e4a3ee40308fb5034a12ac00a8fc50986170a00ac2ab001e3c941138009087a00540d08f76802b002406e800f1e4a076c08e4009802200247de801500c611447e281a71f5a01dc0a4406380ee018c7e080091f7a003c79283c7169501de00a80631f8200247de800f1e4a01dc7d681a7023501de0318fc100123ef40078f25098e3a5200ac0bd1f6e02ec0048fbd00da01dc0668fb50556003c7928fe500be005495c80891f7e112c1ea4015817a3edc0048fbd00da0f54941800f1e4a017c03b8fe5017603347da82ab00123ef42258fbf01124b7c932822708a23f1484b876700c63f042298fc90c8e0b1c1b180bd1f6e0d7c1ae830f065e0cfc1018faf002a031c0b140bd80c63f0405d80091f7a01dc0668fb50556003c79282271fca017c0438ecd0b360f1c7dd83771d3a36ac7df8fc90bda336c1b1875c80c7018c0048fbd001e3c9403b80cd1f6a089c7f280bd0b3645dc7dd8041021221343d3410980123ef422280bd0b360ec41b781091f7e3f2403683d51f6e17b47e380bb1bbe37741ee83ff14a211f205ec1091f7e3f240048fbd088a01b408783d51f6e17b40668fb5039e02ec03b82ab001e3c9411380110e5e1d3c3ab881307f21e241318631065e191423e83ff07be141c0ac80bc821f00247de8445017601b403b80cd1f6a0aac0078f25044e3f940878ecd157d043e03b80cd1f6a0aac7f281091f7e02240078f2500be02ec0048fbd044e166c8bb8fbb00823bca084c0091f7a0dfc22280bb00da003c7928077019a3ed47f283d51f6e1e4474e859b021222dc7dd83c91f86131c1c28fad034e3f1205dc10f01763f02087c1191f8a00247de806d086a10bc7e48fbf0122416205dc0091f7a01b405d8fc90876043a05dc1191f8a00247de806d0176416208cc0091f7a01b421984391f82043e9568fbe8013004400480cb021d00260088009061e235c00480cd023100260668fb5027a3f040a9800f1e4a01dc11382ab041249c4383875725c604ec7f283c31f86004403980091d8e0e9c7d884ab02923eb40d38fc5088e458209dc011021f043c62f813a82a716940a3413b82a610dc21e8fbf02763f120a9c13d1f8201dc0668fb505563f940ec814780c63f2209dc13d1f82111c0078f25077a3c6c753847a821f01dc0668fb5001e054a084c21716aa297a066c06b00ee003c79280cd1f824ab47df810f1f7a08c4084410f819a3f04035844501b600bc7e385bd1b6104260668fc100d601dc1e981091f8a111c1ea80db1f6e018c7e485ed021e111c0078f251e3611fa087c0631f8e3edc7f286450cba0cc43038fb3046e236a084c0cd1f8201dc0088fc700c63f2408482ad06ea10dc0448fe5001e3c9402f80112572494c08781f7074e3eb418b8cca821f0ab47f2800f1e4a017c6f287070b3645b46788fb2821308e40d388d6819b3f1c066814680cb0aa403240cd80ee003c79280110b7a07f47e28433019a3f240eb82ad0436) (q (ReplayFast.packedGroup 6 0x2bea1b8c61515c90dbe17a8a8a86cf183452c4359803e0fda0f1c35303c50d3e3688b22869b1b4c48c434790f2229a1a1c92d12250cee19188cc86731d849b9842684ff09fc39d4333867e483442981131ce50cc628c919086371a249c640bb817639c41e183bf07763e2a05dc0bb06360f241e28f92863744241e58f88817702ec8854319872613cc6c24315856a0bde22c864e85d32ecc8a442c78a6222ca161c25f01010abe16b8b9c8553055c594413d8c2a0b4c09e8afa853318840ec428f8f421fa20efc21103bd08ce119901e84e7055c41342638dc246fc32642618a6e1d3212fc61725f1095687186c084730d3c42542339d46164a116c6b10d91089e2bc85a6842f13d46ba40bb8176449a109c39507360154213420b8b2a49640ea420785e236d2101cba507e2036a0fec355012e457414641f78d361acc6b8869883e7187c1a692f083b7190430141d990361922044c6210111075e3528e03140507561768345061907369a9831c8393086c12341b38c1e4be20d6c55521fd06960088693195905c612b9090827b07d40fc861525c9041e2ce8b18809711540cb808d035a07549df804b0db207540d28197035a066c0468107027a4d845ed8426827b1b6415b81810855041e5a7804b0cfe19ec341869b0db207540d281ad0336065c0468455027a041c9b082c918da05a439e836d05ae2f742f4876d26f62e7a09ecb4f011a1154405851902d231b41b682d717ba17a43b68ecb006a24c2083c6d9022611542a0920d067e06cc636404b83aa06940cb81ad0336044c964808d08aa012c1b08169067a154416481c925f21adc0e6869909762f6c2ba404b83aa06940cb81ad0336044c964814f011a115430d852702ea0d5c28b804b0a9e072436d86b919b2073434c82e9062a4efc1b682d701fa2f740eb81f50aa604940c08133007204f45848b6302b2041a09ec9a703ca0d44186877122a21f7437383370d5231a2083c1eb02e1012e0cb81ad0336044c1ab920d03aa0694964808d08aa150435d810726a24efc5a78d631b862c8c18988a5194a01dc5a3805900962fbc57384790279041e0cb819b2592473435d8197035a066c0898357241a150428b81d5034a4b2404684550c36149c5a78d630b6e16bc174831509ba049465f88eb17de11e408382d717ba075c27186e510ae21743f887730fd607649428bb71a0e07ac1a8830c83b333fc5ad8d8b16ea2fa20ebc6e5237e4a920eac729033507462a881cf82d20d820d6c19708aa0d7c1ae82f102d2154435d8b270359072622a8b4f019a190a0d6c19706ba05a4164845503360cfc0b2808d035a2d3c3218def019a183433f88eb0c122a2421583f4835b06941af8455032e0d740b485510d76066c0b286d305e202340d686d9039a072434c41cd9762370c02586530caa041a0e4c19706be0d740b484550aa20b2417886bb099a0c742dc820f0d9617d20d6c19706ba05a4164845503360cfc0b2808d035a161430481b3056e23ac21541b395120fd20d6c19706ba05a416486d3034a11540cd8165011a18fc36d8def197e041c16d8e0a834b48d482c4191833e1a420c5c4c30299061e2bc86ad0cf1058e27b845b0a6612020acc15902c62cd20c0c05915120e6a0bdc021006204ba0b8cf5b213a419c0cf888e82c70e34597415f80b224d20adc28504fa42ca0acc391165d054e2ee9350828f25b40948a06828703d405a414184ae2aca09fc3931a1504f689c911d078e3e9209dcde9045208847b3411d8c1e3cca08dc67b0d0a456208cc03504d5043e2c680108213184413482a48203118c32440f18c2a07c424440cd8d9e3a7a065c61505a619b2064c617054d031e230922c8187376c50340c19c8e35ba05ec3a50b5902ee73883c71f2902262bc8c9c80ef1304039c4510a9d018e176835303d60ce412b886102f60c32030c16506820a540c9405f829e4242020c38b03c23c2200ac2cb06d9004e30882690c1100461f68d80801f03e405740098c2e1d62003c63b0c82113c30440058c1e374a001c007061e01047da8013002a3eb40078f25000a000c00480dd002201849c58fb3007e3b840398fb70e0e0754661872300be0b5c77b871280c3003c002800300c20022003c00f000a000c004800700c33ee408382ad028d001e0208fb5000600547d6800901a603440078f250022377c6ee81ad00c23edc77082b11f663f249c581d10466171c003406180823ed400980151f5a003c79280050012037400881d500be3ebc45a8039007e3ecc119828f03e5017e7c38e731d950106002800300220abc7db80411f5e066c7c34041802a3eb41888003055e3edc00482ab1f72004c0078f2501ba22d4020803f1f763ecc0c58fc68027003c792813f001e3c9404480611da500160018009001e3c940808fb905563ed40028089045a01847d9400580123bfc0078f2502023ee45a9800305523edc1568fc905563ed4064800901ba0354068800f1e4a00446ef8ddd0b921df418983191a0212ac7868f450e0d000e00a8fad001203740078f250006032c009800501863bfa009c0c71f72003c792822701763ed2002c003001e031c004810700263efc7d880bd1f7a00547d68f2500be3ed400287070e4649c43b08e9d0956166c7968820802700547d6800f087610e400940059f62017c7da80151f5a) (ReplayFast.packedGroup 6 0x6c4aa45ef80364efa1eac01b07a9054600d81508bab006c6f145d3803638ca2e6c01b1bc1172e00d90588b93006c37b45c58036473a06dc01b01b500de00d80368b873f8c06680948367097c0d980aa8b8313f48f745bfa71202d407b86688a4336dc2904017803648f400b88108b77006c0568ebf1e522fcc62181988b6308c47b545ad8ce649f218cc617128101e61c983190cde19c403c85928b3b2a1c4a64513815a2fcc0cc83d30a25160e01191908b03185c05682a489bb1c045fd864a89b3006c656816b1ca60fb4306833f020e181c82c84750827027c213428d8d2e208a109c213238909c6138833f195909c630783ed0022181c2c28b4e830f394c6bd812f8d260fb40088d0d0a41036600d859c81a749f47518b5c80db028426d406b904a0402034c01b11c63934132849480cf0cfc92f402986d64d6a013c6c11e064a42012c5850c22182c3b68d4680370364097928101b216b4097869b24ba034c012801b0052009c2b281331102240c43d85cd090a4c0418483070602250440885bb175a0ad4049829b05c621a49cd828d111a224c3b28186804f00a4293812f004e16b403591ef110221ec24280670b064d22033c12f23de21b417586c90d62224c34e889f21fe215c4148579111900a606c812f0052006c01285ad00ce173c096887b26021ac403688812696139c82b4067825e1ad4013806b00ce1b0c1269348805304bc013806b00ce009400d86c70d9204cc014888110f6240c034827110ca171c7a083091ec909c609780270b5a01b40358067048e4e6c165934b111a21a40f590d280d3009c2d6806d00d601a40338271048e0b2c446886903d623ca138c0d9025e1a6c92e806b00d24d2418d85371106147420985708053006c06c8025026616b401481bb0ad64c041cd85cc81b304bc60986c7025e1364293802701b2034c03580690052009400d82710bbe11fc3f185b102660e6c2e6887b10da22341c88309252909c609784d90a4e17043f1402789ba09c4440812f2502006c01281331206036406980272692170c9cd847f03f617349808f29112622342ea830726f909c609786b50b0216fc1384581825e13642fd87e289bb12ac2c0812f00da009400d87e3026616fc98082710d6213742e2934b20ad17162b585d289bb04bc358806d09ba1b0c9a5905a8b7f04bc2d6925d003625040dd881117364d3c7624271825e240c364801b004a04cc34d925d01b2034c01393010b9a18042e285bf04e207ea2d7c3bd21d116062e2812f09c61b2435881e11a7a16ba072c58101c916be449888d190e227a26ec5ad025e1b348f79225269104be45185af00da01ac0348c0f0636301435d812f09c613722d7c8a3181e30142d7812f8b5a01ac2f7812f05b201b42e486b90bae186c9bb412f8b5a172c09788110a0904be09785cb0bfe1806069856b038117fe1b685ac8b97172c43285ff025e16b492e80d901a620443f1847f171637348ac8c268bff228c2e5806b00ce17fc0f0824710c917fe2e580250036009c09a85ff115207e446584f5205517fe00d8025026a49740358067004e091c980888d10be07ec1a98e4b113218442ff8dcd0db517fe92e85af0bfb386c36d45ef8b9621922e8c57923a904be2f785ad004a006c2e88811025d17ee29385b08bdf17442d688112602174e48185cc8ba301b403389030a0a02ea2e6c06d00ce3cf482a904b077a3cfa2e5c32b11451726451889f11f6224a2e3c22f045242ba1a4c34904e5171600d802703f1170e26c852718261f8c9d085c18b624d22119c3910af208ca2dfce410b5916ee2d6925d01a6006c5d68fe3190916d62a092ee819302b406445b180da01ac034831b1ccd16be27a84ef124516b643b85ad0652228a209c4130db516b61af806900d60c6c60281c506b916961128f588b3f04743498e5287fb06dc1fe458d80b23112031c7ef0ff21f743b2877900c515f61a98a6c8ae70e3c48345698ad23e84610912a8adf08dc63745698ec62d447cc455b88be119462b454986a61522111c579044505de0bb8ae082fb055c474417794e205f40bb8fcc8aaf243478b4555812e000a2a8d11d225e0ee489c4549982a04a420d4235846a2f32042c08512a514ce1c992be892f2bac5e34495892e125401b452f89e629d2111c7f50f4220042cb83cf044616aa227c013089e2fda296c34b06a62a62294c32913d1149623b86688a2f0e94457450b8aca11e226dc26911811356047905889a70cf46da427da16e3fb413e90c089a315e40f48596899f448c87c85ed222513361a28a5c8997123c26d44c9825225c225dcc6b000512ce2a1852089630e444b144af820a11fa245c4710cda109c07b8489884e4d1c211448189ce46ec44383cc88f74e742bc859e800b0fb4002445d89d6123429488ec88b7118c3274045808a4a8c96744538652275a220c1ef03e200da06fc0df246510fe0948a00887b21bc506443ba2a23c8a21cc3ed084d100e20189e2886b27a4193898c886311c4336442f8b660c7220dc7c90619100e193898687ef130c6e4813687eb37f451c43df868a0d4c54a43dd891a14dc25943db868a1bfa1cec69f07390b0e0d982c28743139c3e7439987d215ba071c0e319f90e163068c9286b300c41ac43838c2635321bfc6cf19890dee1698cae86ef1adc65243738c2a))) (q (ReplayFast.packedGroup 6 0x2f421f9c9f91b11041e01b83f3020d288e8ce859483b711540ed49f98d262f2a292d3250a4927a639f911a858b0b143254315862a0e2c7d449558a4e186c2cf4845908a49f23afc75f1481241e51c8391141915d678a8d430cc90d9e74e8907006a0d9a0dfc1bf0ae9254e6bb8428929f121c513494d8c4228f249dc343163d24d671c9200926315e42d38eb50b291276648907287d720b469091970fea127208cc58b02320faa497c0d50c810d9e2c583668aa302ec1218551125e445c1df910e925f0f141dd912a90f721ec2d749238c3e351248ec919123a34e2410c84b1c9646643f683911041093610d824c923b0e341c88d0892330e3c1c88ce6922f290c51e8c87147104e642989ff138e280409c89628ecf1d9c4fe49138af23852485c4fd0a0a1acc9d049079b563a740ee490398ba28e214cc6a705310fae1f58d8091fb2b2c28f48f398ba3aec06143ef87de1802476c3931419239e6508a0891bf34244148da091b70e3467c48d990a6287a46bcb3d0a562cea467c47501ea1092257c8af095d233644f8899913208bc11490ac91333d841108f6e91070ef4867470f81a242fa375c6b70cde175a0cfc899110501d60ce819f0dd601d438748cb946e0e4450548af81aa0b8a454c5450b8905e645788ff077a34a400188a902f24042460c60d0cd91976524865d006d22e67a5904b077a415245bc3c70782440245acf3b1e7d22ce71e8e43209122a680d83bd2039228e520913b148522863058618913f227c517846113e5032e0658e2287df0fbc06d487b8622239c43d8f491e8d227e22f846513f5227630889468d4b11f4224865501ae1a9244cc8991ede0f24874489987960f147b54897a1de43ac1dc90f2912708847b94007800e1812447cf6321b60f04868405980b20e6a446d2f906c1032e92b80ca91073dc487583c721e516be2d7888291131a7c64d4879941228d45118cfb13f121be36d82b70c31133e43c84cf077a21ba443c231045e08a485448859eba3d841dc8f5a91073dbc7b583b91ed916be2d783c70782439a2d7c5af21d922067bf83b91f010a067bc82811eb521ee1e383bd20dd21e67ce8f7d0bda3eaa43bc10505c521be89a91250bda43ea436c61f03b1191e8a091070c8e44e2434c0d5234e4a1a060ce470181219e1c8871525e5219622f8d108183354c29b80c090c33324327485f872233cc80f4853905a1fd41c885930ce6465a284c7f1100a4bc465c85088b033fc42c046a38d421a8c659484d8b26211633984a6908713cc2b1438782d20e1a2d6c5ad18990a96047808b054921061a98a9e906332240a88d9301b520a630f9290904f020462c4825a106276a2ffcf290bfe002218ac3150191208669d939d19c513262648a0a9037119467c441d92d634bc4f144058c261012034d28f00d101e6279807887bb1b4420e41b18d520f72077c0ef03611cd62388b2486b300cc1ac412781ce049a311c0d70c45018617c8060837308ec0dc44b581d212d20d8c1a10361039635680e48c3b160430e8bf289db1cd427984ed1569206627a89da9027185c0528d96901b0e441c789ec8fc73b6415347e189c615d448647df90ae3a923e8c35106962be2287c1bb0a1e2eb23e7c34513251f261a589e88f7b149c5fe47a986960d1462447a7852e3b023d2cc3909e630723ccc32313751e5e1a98a8281e3029c0784793804207bc5fc47318c2a1cc41bd478f9a36352c467907c8f130d4c1a88a448f070b643c0c25126b2093a3bec34506a22dba3b9d09d1eb60644833476f87263052206cba708191db639882a08ecf0e346904763864626fa3aec1310005106e1a9841a8eb70a9c3acced904a11d5e1a2835117191d4e27a8a0487130e242fd474f814a109a3a6c3451629073634a81cc8e67124c399474b859620423a4c351068a0d4c5c7808114d11cee27a8a0a8afb0d441a2857d01022e4a39cc5371ac9045e08b88ea8e6b1ce455c47338d762f22398c3690545032e333862701951cbe23a872d88da036a08ac58f0229170e36985c284e709cc509472b92d627d404b89a08e530d4c7f547258b1e1f52391c01f016507760ee86068e270d441a28af68917184c245409f884e147404f84948e23184c9db470d891a14dc1a444e98a8222e2139c4e9140904e6246853704e503ce29b848d063a04e4079470b8a86147415e923d07de0fc476e470783c203221b7c36f1c191c0e2988bc08df706a45e0441b890a04a420d84a2835f11c40648009035e3ca237bc3230e051bce29c883d0a4e1c0417b923c8cbb124432e42d7837a0b5c1b646f18c3e0402373c6d118a118ce3198e648863184c21844cb8a82132a372c2cb1962251a26ec61f09b919ee0dd92490cf6173a2fbc63901b5112e31c93270896374a202c2dd0fa10f662bd87810f061fb41ec88090b2e4ec420285f68db30b5c06d46a581b2182a348c2e7053d0c5618a8f288d1f093463382488d1709346d982488cfb36fc12844d581ee02d200dc01b09a9125600d8494892f006c24b444180361102101c01b040519ee00d8ebc820f006c083467980364c2a337c01b1761197600d8bb48cb7006c63046578036247232ac01b2559194e00d8c748c7b006c6e8463180362f72313c01b17b1188e00d8c468c13006c5cc460180362e922ffc01b16010ade00d82b68bf7) (q (ReplayFast.packedGroup 6 0x2e6a13dc4dd04f60c9440882cb12950c9642284dd04f6252c34f82cb01920784959808f0dee0c94555862727850e7634f92e123fa106441b83050ce63aca192c0ad032e0b2c33b427b84f6137433d84e306462644156c35119d909ee42284dd04f606ec33d84e3055a301c3a042ad89ba09ec33d84e310220ad43b186f325c109ee4a586f704f6195434f93c31ace243a13dc4dd04f60a243b183250dee06dc19987990b0a0ab2199d2e1107a1c0440088370fe21a7c2bc8fa9129218841dc85a6864b1d8c37b8ffb278509ee192827b09ba0c943b1828906650c96192838b27861bdc1ce4325864a09ec26e83250c1e2f443b183338dee48544aa88fb0c361e642c282ad1df20ccc8e4432589ba020424d8e410649126e26e86f706da0ad454d8c00864b1f0424d869f26e21c4c192877c8e3f0ebc3c8845124790d361a6871e8e47044c4754627836e185c056894701b60f9c5f980090c4e4d7c73546f1951223ac53346778e7a4aca2fcc613238d14d63428e3487f322bc32042ad8bee0ab21f0c3ed10450ab63078a6d0c0509ee30791c71b12040406a85ee8203362430780db0cb63862076c0351241003613d80da800317e468f845b1c0a1bc4080852b0a6a03b415682bf24561da4000800d07f221241f08df2853b0a745cd456f8cba1c8c906452f9a56480226ec67709ba252a19bc6d50f0e055c19b44dd94ca254426e856f064614ba2b7c3230e62184c55f9257242a186c202872d12011376970883d12a21cc453d856f0c2e1d8c26e93c294f71cc497088370c2611c4480861b0a124f0a37bc6bd0ded195630792150c361014480846d0caa0f54303495186c21cc44a8856f14cb13d448747a58c361e5e2719214857b0b5c15e449b8646126a297c7970f4a2a0453283530a5e29ea540c69f15322a545b9937116f11e5e34f873125c22afc8fe883d0c2e1e5c26e835315010af615e80da957f1a7c54c91fc95631a7c97091fd107a13741ef4a658e62185c34f8c01105a1e9426e8a64952b1a7c5778a65986e4dc460d4955a42a255429c471188e2348c38849518d9e185c92d86db0cfe25423a7c61707da0f7433f811d0cb61cbc3a749bda4ae033433f895106c126be23890190c261014334848907ca17120c3c3ed00261a4c0c3495b86a60d44532495184d2113c77180da88773aec21d87ee901f495c0c18a951c45018e03192428e63203c398494392a232a240cc5db0195203e40c80b103c20d4c40748198646256a296ca3522d2287a058c0b11bfa02c440c852d0162206410b89428ddf0e443774819865202c440c8c0091a325241dc887c8e670cac59941ad90ae20740d689488c6718342ed863289ef13d427b8cdc816302c435e8ae718021ccc1ab895c908b0c8c561890f1aea26ba3c9c1eb012e3f9a058c0b105760cac4be895706a620bc42587c70fda2f541c98129108902c605887330d7a19f43c944ada1fe12b443e489d8af223423c9c1310f264c14395800305ae02d23c9c959113902c639980b10f2626f250bc9f5071a2812058d25706f60dcc71181bd06ae036c058846f0042060c32d8274937b256493d8bd48f271ccc3c989bd113a27d45588a04913b30044258a170fda203446a44e99b763a74274467d85960b5c1ab889d0cfa091a44ec2cb1b9e460c44e8c4b053d26f61ab84cc8f270b6430a925706f60b5c3c9835711830f5413a865b08de060a399c94b0e66230427d8323137a26bc72a890e91832afc4608958957f0c8c4d78ab1121d2306165809d06c11cce191835312b51cc619189ae8b1308840ac456fa5c220dc4608c0087df00bc1f744d980661cca014d2750051077e2c481de87b315bc2f4409f81a2027a138c2d30e61068e0f583d8802f492400b4025804a374a0c3c4d904e2061a042c1a30109155e34d8556858f1aa416343338666019a55ccdaf1519291e1a98345148d078e1c981e2956b024c5d646958c2204245e9808b014e036c227869501b2059472d4ab3a4921c2c06d45ad8fe216b2547c353068a2a3a4aec353068a2572003c61104d22fdc2fb800694c7188494845ad872616b2460d2db14c519ae26a9389016a19ac4609324956313d41c686ee88134a44204861b18512abe19489e4955b0ca48a348c986520cac46446ef8dfe20dc5a286c08b6b121437a44e98d7616d41fb84e8887f12a48d1843f12cd1a8e19486a28d1b1af437741cd8d261a340e647238e462a3254dc0810afa168c34f8351153519760dd92d8899b0d441a984cc83bf0bcc0ef454f8cba00dc34b83ab09c10a462a7829108aa19a2279c35704e90e7e5ea84f3073d2a7e195898c953b0b2c0214a9b978a2f9c5c8834526e12a661a9835114b52a560de865a94c70d4c1a88a6292b30d4c1a889589517112422a856c82bb0ca40ae4a8790161d02542c0b5264a16fa29dc08b01a214ea4f3c9e706391a46047808b01a21a421ebca2707ae27f2538c067024506d62c281b494a7294c5818097166929b61f380da94d73aec64147a780a61e9a45bc4f110a520d624388348f831f044c2406b80d6347a440ca9d116e220228bc96b1466145c5094a5f8fde29768a890729037118440d4a59929a290a524c6a90d4e355a498c3a5126127e66948d250005218e00e89f88a4b02bc07b852482f305e44314a458cb618124fcc02f0736) (ReplayFast.packedGroup 6 0x32c0268617046d013669f8b57009a080c0d586bd121a13fc78c8f170db5030e0ae870f01862f541cf8acc8187009c0338d3f16ae01340d5802700ce057469f81e101960d5c10786b90d7a24341ce84ec80cf009c0ae80cb0246030c03380c9037e0574033802702de09443f1861109e63b6414f40c382ba009c06580c302470ad41658a9f035a1884325881f10720e7c97040c382ba009c06580c3153e06b41cf83328187019c0588617054e009c3ac406782ba009c06580c30596019a061c1e1153e321c0d6406780ce05740f780c30c2e4acc10181b480cf05740e182cb004e05740e180c30262189c1b680cb234e19048d38617040607bc1ab81c10baa3b8c08180fb04ea093c9af83170626110424981230872019a101c08f01160a8a0e1c1e1035a0e7c29741ad86562622061c15d004e032c061415d804e1af42fa834702ba070c10781ab03e224f434583911dda3bbc8ac81ac83872abc49e84f5126906ae10783770d1e17ec10b844082df08340f7824882bb1af42fa802702de083c0ae893d0a020e4488e868b03e239ac4628587173d05be0d58aaf0af205740e186bd0bea009c167843102de39420e1c15d155e15e42949201106e20f43f888010e0223447d441ab8d7a17d40138329155a06ac35c820f038614a428185571e32119489c915908f1070e35e85f5059e325c1248aa703c2230a0d5caad06521af42fa8027155e15e490088370fe21eac28192ed1ca224f41018391059e407c2cb8707038606ac8524203955a1af427f869f062a070c996813123fa42940bf906283ff080c1f7860883f301e41524027804e1af42fa8271048e07e40ff8e23037a036c237863703050bde4ae8c0084e307e401386bd03fe17d471181a90d3e2f541cf859d25c2485441f861b0fd6060c22c872f10861cca123c6bd0bcd07fe92b88c883f3009c35e85e8837f0e7c97088370f561fc45ea869f0b3a06fc18291fc837f2f5439993710b2a19cc9d74079805a00740fc4027804e01e413886150bb622b40df82d706ae036c23785451202203c30d865709ee422c372844109221e5c95e41bf859e185435e8aaf0af21a840d684710e22186c17b8813054e03240df8ed909c6091c36081ff0b510bde55786a10af2078449e84f50722115c360427180f2009c35e85e1041e09c416b82f70c2e1b940f8886301b60adc2a283ad0ada422c3d286ea85ef0b2c40882d70d7a19f41ca813103c20da417b809101ae48ec23e88b30d3e326c48d42f783e2083c06d8545075a422c33784410dd62e042fb8ad884e3102c49e4217828a2a920d6c6bd1ca2085c49e407980f206b4138861524ae1cbc480861b0d7a2b9c90a42c9a64a02b40e0427180f206b430a8357059609c4058837b0dca20c496886db0cfe13da138c1ad0bb6009c03c86bd0a0a136471192570c2a1aec220849104e20abc1f780db0752188c7fc82c9120109c635e8ae71c4618548d38875163e24020d6c079004e1af42f0820f06ae2b9c28282370c2e2b2437281ef03e2090c3a381ad028a110424883ab1ff21bac164805708aa0e6475f82fd0bfd06b60f785e106ae083c35d8aa517fe1a0c17a81ac846f1af42828ae70ca906b62f081f10882153c1d583d90592172c1cc81b7014a012a03cc68d065224f496e8b2a804f06b403c874b00f2009c0d6827102ba01e401381ad0a5208dc15a92e10b4620f4553870105ee174a11bc93d019207844444079835a009c056861700f20b2c4a392b303de023c0dac32509e501e654981ad004e185c194893d072201e42ed82cf0d462abc06486c10af2078422b40798d7a178429486b9041e34c496e861b106e06d43608aa70ce2020a013c1ad00f21d2c35e8e51071e057401385db0ba22aba013c6bd071e05742f085290d72083c230869f03e6009c553861b0c2206d203cc1ad0d7a2a4c281807905961bcc1ab861524ae03c4157829101b6460c4778747046e0dec372891f0db619fe33f8384846f176c0f082370d3e0e5435e850315262aac37b803302ce0ecc3628fa3225a0ef488d46f782922ffc18d83850a3a21e2379c6bd0a062a4c32ac479072a203444f911480f31af4728832900f224f2138c2cf035d06b60d682710c2e195435c8819041e0d5c37281e1073b1af41a18617073a1af41a18b1f0369195630b86bd0bc2495c397893b120109c60d686bd0162078411b82710d7220641ab834309da0b5c32a86778c222f8c2fb81b489db02c40f084ec8cab2fb41ef8ffb1b4d09c605881ef035a1af42f0835724ae388c32a82d7118209c232ac3950d7a140405891a7076a21d42a844f7846e247c1bd44ed89da2fb21cecbed1562369a0d6c15d25c220dc96d893c8187030c97088370fe20e72061c4f701861cec0d68a030b5b16b442b9072835b030c3108463035a48b43f8830511e50e766008305060e3aec1ce8a06862b1af4351893d0a522abc0ae859d0d8215e45118e51106e20f40f087f10e020c52256c7fd10ae12b2313c69f0d7a2434360883718020c143d587f11d76165437f867306a60c1c2518abc89db13b44788307073913b61a984ec86530ca44f045d3a4b63ca400483e70ba6169e0568ebf0e46065a24dc1810335106630784270c063604051801a84270fb4307821283b7076c30143e18c1e1b3c8b583e0864b02b430789470c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x182c28a886915a501a63ea84fc80c34d442f28053804e01844538061005e00ac00e802d27721ad4029884f00da1b240a9933509c601a472b92491b4e48ec43388f080db0184029884f11c24ee403682cb19ea0f9a036caa111b901a600e802f073600ac0689183011e00b492d86a506fe21ac40681fb03d60572030c027049e01b49dc80d9112a1e141a28615059e0ccc36980610db606bc11b83951d920d944f54061804e093c03680d9277222543c283450666028452082f1059e03c45188061035a01a40534061a7720d1419982f10f0a0b3c44a80f10d72083c56e85db048e06ac1248cbd17d6018470640a78af6189455b8857100a17cc12983412566053c0b48e510a22289a034c5270a5601a451340a185e20b3c30a84db1cb609a405080a7148903669dc82d906ae390415282ad036e20640658615037603c406d80d909ee0e2437280ad03c207bc08492430fde4544152861501b623bc156812b03fe1ee41a2889a82570a440b3873f063904261a28c8a81b3185416c88ef01e220649dc865b070a060c34985f90b1603644858ae70736249428e891d09b227a2036c24f004e04ac084889514861e141a2833300da29040d1861f0af6327c72880ad0c2e0adc17241a3804e04ac084824f112a1e141a2833300da29045218a310c3e34c40d1406d85e2396c0538007059a01b217bc305190d0426127812b02121f220b2c62508750426095824f02a60d2c1828c8713c9029e2c5816501b2110405381088257093c013812b0862009c127812b08164e6c1ab809b05ee0f7a04dc69b0135102e205843187de0b2c1ab88110559102e1d5835706fe1332095c24f0256102c1f38027060a0d141ab8c791916047464643e7a73647bc31d801509c60d5c1f381a9060a0d1421887f70fd610e463b855b0ac510e621887f70fd6321c6398d1f18a910c69218a6a8817102c127834506ae009c4eb440b86fe04ae127840b0256093c205939b06ae1d242be8aff08331a9c310846503b1102e01383ef86ae0a92095c24f27360d5c57f8ca306a20d145c3855b17262e3c1c78088813704ac04d43ab837600543678ca307550f9e54e831887b3227c86341f1917222d20a2c1c11dc6204c0f884410bf6124c0a28a7087532b9c28283a8825f04bc729432d865a1dec3cd438985460a9c0e984f286d3183406d865b11de077218ec6af0dc5026e94083570d6a4d449cd869b10220abc165823b265e1b64546856f08d602a491e844d08a2026c36d836908420f645ff838906390f6634d81490b1e2c72095c6d110220b2c437812a875b083c2698aa482570dac09586d880e7083c1d686b900e6175a1d6c69317fe330447e40738ec201cc0b3c51d02ce052418d43aba5024d4440882af06ae08ec2b7836915650ea62f09062873f183c40891c70db20adc1f384192479048e408867b02461b621b7c1eb12610d76368820f06ba330447e83698d6a1a6c349869706dd0d761078add06b9093e1b48053a772014c9408153073e093c1d442ff890e0bfa1d4ca0304e2282a1cfca2b116e281a029c3690d6a014c364839d89c6214a17fd26f23460bfc3e287f50b2d014e1b493b902a6281c4ff805314150dde27591f486d3009c506839106290d1e35692f31d6a249a19cc8590fe6249a199c453189d0ba61c782e927390cae1c78e448653150c98484b280c707ac0314315a332212c18487ed0f86213217bc305068a0d4c6438a90855b0d141a98a96854b0d441a28b9484eb15e462d427188ca083212ec465058d093e1c8937c848f176c5ab40cf81d618bc06742378722068a029c49d1139003e029800e842f188490b420d8c4248b2101ca5f1f5107e627886a7074a14c46b241db8ec20ce421441c3a48a3ea20dfcd2106120faa0d6c34b19a9068e1a58caa82e3117c64a416f88ca14c46aa415da18a431c1e08884823b119465040e3a28a21946cc40119ca604740088cd10035037e3078e5307da076a02bc4650111009e071805701be138c33d815d004e256435f882f10961f1c0b7899d1cba266424386f9094e0bfc2c887fe82df47e43ee81eb0c561be424f8a0112c60d5c4e381571861057606f805701c6138c496867b0d762db426583571b91048e385848f0a01038e26b80df80ae009c1ab82ad0f9e3002061c10501b611bc171406787ce077202bc02700ce265449e805706a207ac058c84b1c2a46648e88675093e0c3202bc02700ad019e1a5893d09ea1bba02bcc01159a38da026c3a521a9010e12b81a302e1009e013815d019601340218a9f00ae204433d924909c618c47fd88fb211e06b430886b90895015e021815d06ae2f5427a82f680870574026802701960d8c10e82cb05ae05bc40880430c2e1844058836909e60784098805709921a7c45892d680af0c3c822903d0006038c3b5870925061eb4818823501be3d0a021c15d05960db4013804316ae097469f4043809a05741658811004e04c40b780cb00ce13cc31d82a10086078436d80571c3d019e0ae82cb004e1d6c026815d0596204401381310196078402b8e1f0505015e2648c87028d01360ae804d0596015c30b81be80af057402682cb03f2057402682cb073e009c0658a9f056a019c35c85a3211e112c318404d8186013449c81bf01924acc9ca80ed03a6015c01b805b0b7501360ae8067004e) (q (ReplayFast.packedGroup 6 0xc9c4ed89e5072213443fb87c7234638744ef40f18d6a1b24271805312fe0e444298307060a1c542cc40ef80161ad405486c90d8e1764271861500a6388c1ab80ef021203c40f48a0313e633ec70e8a1c82130b4c30a872f0306016c164838880b71cbc0c186350cb61754771813d06e6099c11f805b119d03c60f48e23035203c41c88e7b0fca215c2b184590306186c7418f2303f62882078c9c7068a0422077c9851c4606a436486c70bb2138c30a869b01de0e4473d87e510ae158c22c81830c363c8c4c440ef89c62d043538bc11cea235a054c053026e02a421a80ef04220c9c0784211864e08444ed40ef815225ec077834b0403214c4bf4137a3de138c1ab8201026e214c501420180a647bc2718357046e0802103c39125ba081a11bc1e9046e282c4ea8391068a466211bc11d068a271c108c39125ba1194103c79d1afe0f42100c97f12f207fe1a2885283f71b442bf41f78d4e1aa45a441df86961d320d1c69b015a185c18c8e3f1615068640e93a70ac504de1a289cc823b4c340d4836d056a24fa084d1990722244c50340e7864e265201bc7d30fdd002e029800b03f6039c19380a901e2333401b40f189e2276a01bc03713b5039e05487d101ce03be278897e81cf00dc4bf40a9930a0c9c4f04085864e257a03bc95308f1018635386a91a3100de1c883ea801747bc9a8869b00a60c3c0fa806106ae002c8f1803706da17bc136932f0cbe19642168e7509fa02a40f487190e4a092c906839500ee203484e8f5b21664334843906701ce0ac404240a980a647bc9a8836d265e197c331869b1cea13f48f1835703ea0d8c013830f014e1c64392824b241a0e540ac81a3210e131c1969066806f002c030805303ea4d9401b81e90e32092c05f8395101a06aa03bc1e900a607d426380690cc6068a034c31700d900de8f7805326ca06a48f1835703ea138c38980370e32092c410403781720424368824b02b23912005c03702ea01841ab805303ea4d448f783630d36002c1b682b5265e22bc31f82e3020a03dc03b85c1095617940f48719015201a4100819b0b9a0604544920d084a141c24783311cce16f4050889902ce10cc07781a10ab21bf2054c719095605d427184c3098e066c18b80f119ee0494050889902ce15dc07781a10ab216543a187f70ff21f6c3e387650a7e48fc5df8827050e34b203bc05303f601da005c03700c20d5c02981f526a21a6c9b285c10bca047405f813704da01b40ef85b90b7a16cc189800b0faa125c90681e903ee02a423c81a2815302a42c686e9035608c41de90bc826f014c030803723de1704271835703521c4c08e810900ed04760db869b1cea186498a80da817307ac5834069a3de4d4435a869b05ea10bc0344077931a261408e898a806f01dc01b93510cbe014c0fa80a726a24cbc38c894080ef47bc27e803700a622bc9a885e5265e07d405f80a70e3201841ab86b50d3607fc24783f70c7e04dc03b851501722ffa09bc48f026e14847338db5106508061ca880d07b107fe02980a7026213340fa925f23320b8c07b8177096107ee02980a6806f00dc1b641f7934a269c08e899e80e325fc4ab898b0252219a01bc06100a607d49b291a7006e478c038806d0422085401a83b10c8607040818405034501c68d385d500a6018401b897506ae09b49b281f50d361ba4038814318a2056e1ca81592176056c7f3414382620c2400184bb050a40ca02ed02304623cda01bc061006e47bc9a8805326ca469c27e81f506ae138c03685e5035218fc0fd83f717fe2a946a38207098204da01bd1ef09fa014c0fa806106ae09b49a885e503be469c17e93650d6a1a6c2dc85bd0b660804108871903fe1c641ab91a7099a1ad434d9199071600dc30c83130baa2bf201bc7d50262050c0fb805d06b62e0401b42118262079c115822f1cba3ce2100c35726a2014c2f285b90b6616f48f784fd0352138c35a869b03f61b440ffc48f0a2907ee26681091c96262a0fbc42b028724140a180f500464b2c24441af844216ba0d6c36d036e0da20d5d0bb04623d6a084c78d2172080206cc22b045e3ce2050c5c71ec9018636780610c1a2502036c0d902110186367805303ea47bc9a883630d6a1a6c0368175194611e4030858500d217040d581ad265e02fc07882e301ee066c0998039014223341ca81590ee506b62c2836d036e17dc59880da83571704030858519461b3c1ab935100a616e42de8025035622bc18981f683574d4403085bd194611e402981f506da4d9405381a3872a20340ae4167a13208a47a74109910e16947aa40d9845608841178f68814f07ac053406d8d3647bc36780610b0a1ad42e081a300c21a6c8f786cf0b0a01a40b385c106ae014c0b69351265e12bc45786b504d601b406c85b701e20c6c733854d195a04220b3c0610b0a1b3c8f786b50d3617040b381a385e608444f341678b8204c434d91ef0d9e01842c2806906ae014c0fa93510d6a09ac0b6806d01b218e42db80f10636399c2a68cad08f20e54084879526ca04ac0b38e5d113e09f20b3d02720520ee4812412b872a4d744fc85890f1d04261ca81f5113e203405090c681e312fc58e40d98b0a175c30584c1026e137a036c58526a21ad434d8313069e01b2053c1e912e902860fa889f03d622644ba406d8b0a1b3c2dc85bd1df2) (ReplayFast.packedGroup 6 0xd5c3ab84e306da06a403cd1f922a2018c038c84708ca28da031cd8b20e6361a02ed23117d6065202dc0a10b8e224a029c72f1649009e06c805c803b2d848c28b5e8017002c01388a7003900ae2f190c2803b00ac029800b0bea009c0318e2306ae00740f48a0d13ae0d147258a4100b608dc4fe40638016009c4d489070c5501861a887b2805f14ac1a4402b803a002c013802f00a617d4015867b12e60d4c0f4843d0df100ae00e8027001607a402985f5141a00ac1ab89d7068a02c2017c0270016014c2fa84e3141a0d5c0ff89d6805b3ca4004838b07a623da015c027001628c452180530bea07a4506802b13520d5c4eb834507d6392c70a86f9105e0e2c1c98a410ce6049421e87d913fa02b42898bef144d00ae0f482b906a24eac1f586ff14820e2c1c9881d13fa192c327860f0c3611648e1894d144e374c243852b07a6459a00ec00b00a6009c4c7400b80160344029801d1bf6035c045802f005600b404686b50d3601e4078806125021b1c1d7839b026621fc031839100e2176410a806d0052064c0bc407180f2034400e8dfb0d220b9c07388d30355018e00580f100c221fc940802b02920244016805306ae4924031925723c608e410a831b07f5018e005802b003a018435a86c9026603440298dfb249248ec376835709c603c403180eb0632069a031c06100164924078829110fd01860788053001601e4068801d1bf6022c015808d026601840e3853b010a05dc11788fe80c3002c00e80f100a601e40688dfb01ae0244017808f005a4d441ab839b0152495c8f188e1042a0ec4036865f0cb2198c30381af01220074017839b01161094410400b81721b4409e857f00e2002c35a86c900c209f41c886c7027a176427192810d36039c94987ef00c602142e1832713ca27744e185790d4e16d2031c39125261fdc3e38c1480c31ad400586c7027a176403880b90da21b24940869b06ae3f8c030812f00a61b447f184e30dce029c40685990fee217c3e389ef0ede2592030c05303ea07a409c8999140e271c4b189ff00c601844988a090c36183408485bf072a27b44068792827b014c09e86b50d921b1c05c80710bca09f41c881df03ce0dfc34d86d122b2138c15981bf0906395c1c381c483cf1ad43648071027a09f41c884e3010a0d4c0df41df80a610d40fa80e705c2079c15c929321761fc499b881d00da3d642de90bd0782193a09ec00b0d6a1b2403880b90da2138c34d8357027a1b6c1bf8319034e06ec40882d10c620a6c55985430336120c91e812508b2077c406824f0949077e50581e911cd069e0d3895d10a5069e478880d126d04f600586b50d921b1c02985e506ae01c405c86d125021a6c07586db0376204417180c301ee48f40cb819b0096146454481810e3e1094012861881d703ac266839c81d707a4505896313320ae457781fd141204244f6407180a61ad400592810d921b1c03885d909c60c3c4bf8989072215e47d487ef0fee1f2c3fd87a3130212141d286ad22863e5c1e784b70b56089c07581a7027904be36d865f102104261cc812f0aca084a038c6b50d92014c271869b03ee01c421a897f25b6207442981df0506097c4be8829131501c60fb800b0d6a1b2402980b90da2138c34d83570db60dfc18c8159040201c40dd88110536066c092810884032c5c5a183451c8907de35a86c900a6138c14380530d6a1b2427183570e26080209cc811265e197c38c86da81731ad400586c70d924a0434d80530272176405c81f704720a942718391010612843e287f5047e0c9c26889e4847f18541698e2310224d9436d80cd02624b5c3764239a5021ad436486c70bb2138c152839109421f143fa929303d2165c2bc89a283ef1ad400592810d8e04e42ec80b904fa28041ab81e903ee12344ff41f7940e271c17680611d6102e6005928100a61ad436381390bb208e436484e3017209244c483910af207dc17f40b98d6a1b1c36484e30172388c11f856b101e01c205cd281106a1764271869b03ea020c1238811265e197c066894101721c62123c391087e1f143fa8fa911aa2c1211cc05312fd04e60059281047204e412382a50d6a1b2427182ad06fe0ace04188bb10a50ab600582390272091c35a86c70d360d5c1488811151a2ae499780ad072a0e4439042a5890e121450742918d6a1b242718391087e093e3e287f51251091e00586b50d8e4a0434d827d06ae093c4088a8d15724cbc05687a703d21c6209cc6b50d92138c34d805302720a14073824903ce09f467d824703662e14429427d864e276a09cc05303ea04c409c80e7086a0b840f382b920460c9c41241398d6a1b24271928106ae133409c424f9402271c4b1870d13fd08e600586b50d92138c029827d04720dfc11f824912fe121c041898a847f1ad4363869b06ae20445468ab9265e02b40ac83950e4108e635a86c900a6138c127823f12fe0e4460a87c3047225ea127c00b0d6a1b24271928100a60d5c1278a4710a509f635a86c909c6014c13e8285050f25fc3e88852850b0d5c4088aa9151909f602986b50d92138c3c48200849f2cec5268b390e1a2c5a124c983064e277a123c32713b108fe0428956846f0e4c18a42119d46407a09ec2b324a104de0f4885e8213219c4c540ef86962ef2005c0ef0152002c07886150d6a1b1c2ec86c909c6))) (q (ReplayFast.packedGroup 6 0x1074026807080e7465491f404d86a60d2c5514029801600a451c801d0596002c1ab91ef2736138c1b681a900f201341a28c70809b0d146298c7f009a31ea014c00b003a009451c8617059601cc056802880e70b2c1b6939b0d36185c09881c1014a24bc1c4935f07ba0512012c073001637f400e802500ea01cc0058a1305ae036c277807ba42a11bc647407580e6002c6fe8073004a4ee400e800b1c461a7c0d48a29121a1c0c509407381b2009202ec4eb178100c629880d08053328c1c44025804a002c01483f4804b009410e801d04ee002c16582d710220d5c06d8a8f00ba28dc039867d03de01d42cd86b9041e19dc279807b151604c4982834320ca40bc81d80310136248c40b407b951e138c37f8c01103a237a03ac2cb1022002c51b8357151e2ef4519407380160074012805d146e0b5c16580db1022185c15b8073041e0c0c372824302624c141a185010e8e17f2039c2cb0bc2140454583430c8d0176165881100160d5c547939b06fe292451b86ff242e1f7c3108d9a809b18840354025804a002c026890d00ba01d403d92150a72186c03986c480f736346ae80e3058d01d623c890d0a06178489c881b146d0176005804d003a0fd41658025256603240e981b4809b002c0268a29146e27d4231800b1452284c2758a370a62018c0a98a32809b002c00e8025009a28a45098a370c2e02b40ed805d14662ddc50283a110b901760058a29142613ac35a820f0bba0d7445280f3143d013605686170596488c4a0404b88ca018a012c025001628a4509841d09d6002c023ca130d521c0c51440318016284c56f8a04804b007416582770b82243409884ff06c60874005830f260a0ea4821859b041e40bc155820925061dac15f882b01ba231a00ec025001637f400580250576007401286bd008e048c023801d00622db41ab8dc9075a13a2018c00b0dba0094502930504e600c2023c025003a002c34f80470cf60d5c271875723f9011e00586dd12d6287c1ab89cf05da0cda015c75323f9009600e800b004a4a0451c402580560214013800b14720074005869b23de0d5c8f184e30eae013402381bb10220a1443b8e750ae20b8c30c80f7175a065c0258a890a321c7c0124047808e2812026d1e3003a1a6c02681bb10220a1465188af0da221bc17185cd0cf2028c28c8bad03021092026c00b140a0d5c3ab91ef09c6011e9828031996e284a015c085004e0214015800b008e28e400e81f500164d44018865f10220db49828131017100c600e83570d3600c44088e7505ba15ba018c00b260a04c40188a85011500c61ab836700164c14098804d26a200c42e2865909aa023492f85168063002c9828131009a26841ab81f5006205b4058807b0f2a008425d821504d604ac810403183ea00c400f821504d601ec05b806d0286056a026c69b01dd011e042802b03ea002c309804717e235745b285e71b3e07942ba804c808f184c00e847107fe19142a9869b26a20d5c05781bb1022028473a8ca30496171432c932f04da01740238717018a1d1403a871d085a35b4158808708d102be00e83570c2611c40059305026202bc65180f10e8205b4084880b07c612242c18524821326bc194864281e31a6c30980efa6ca33a2057c613003e00cc1cd87350706149448280af07da2a1a015c00b0bca4d442f281f517e22d946cf8da303ca0ae4310802b07f2437a075ced119760ecc1c0851c814332ec6a185a10845021604280a1277200a60a9800b0051031e31080c6810b007404280e7a5020282042c08501b34ee405040b5a59a135493c825080d301a44d4409b86861d9a042c01d0016021436e809b07dd021600580851472007400591ef2736138c05a809b8756026a05ad305146e20b438080b5196e34841c68cea816b34cc5318cde810b0074042867b073e026c280408580164c1451c800b23de4e6c1ab8ca309c6268451b882d100220240428cb71aae318c0a08d58810b345c69980e51a6901a64fe8131087a02d42aa8972803b021400e806900160d5c3ab8ac7003903463548339156d02fe0948e49055102a63538bc0803b0074050c00b147102160058a2880d3002c6fe40678742393a031c55d1d5643fa02dc6212381009e0058402803b002c00e840302a6002c00e8027005328dc4f180ef1465009e00593b908050076005801d23c60d5c3ab8a2923de138c08e8a36803b007401393b903e9009e00e81f526a200741208084803b009c03193b923de138c9a8869b00160d5c514875700520db42f782dd0cbe198c32c932f1cea019c02d801d00d2085444c845f13e901a60108031016604cc0cd405b837207741e9844d00d2028444c855900b501a659f815911ee2d32033c24b19461c6400e82210e360854018917919dd00a6031800b06ae1d5c9dc8a29004e1ad48f784e30d3606a49b284fd005206b4054824b072a007403680690626073425e8fd500cd02361f881dc80cf220411582311109009e03193b9001604c49828067004e02341b64027801602fc9b291a70baa009c529800280cf018c005930502620d5c36e93510c2603441b685ef0cb2019c5199185146903469dc800b017e02e69b280b1804e261a054c34d0e3102860b38221045e3d42031c00b06ae1d5c04282b523f24544031893f146d023626a808b8e56000a042d1ef0016) (q (ReplayFast.packedGroup 6 0x283c5108a010466287a027c0af009e26a436586c70d62266c4cc89a317ae1f143fa939d1341013e1ff80af0052035c05a80c700ee03bc521810714720b6404b83ff071e04ec16b918310a2013c7f3413b84a2250c8004107815e0072077c0af018e007404b80af08c215cc51c40c780520ffc06b80b5012e0d5436386b10262000c0a38107063e0c244ed80c701dd041e0148131012e04a400140ef8d8e1b3427186b10d96035c04b83ff0052000407789ff140e282c1d287830cd605340158fcb1fd20c4411a8fee81df0bac1c6854881af0d5405783211d26263c365898117ae25fa06ac43d0eb902be014800109ba02ba061c7bf22a21884370407b800226b2014c00106be00a400088110cf606ec924807b247a036c79080f70336065c28781d1098223ac2b440b98002252c472407b90224924014810501b500a600080d701aa02e42218449088e0adc237844500f219ec014874b0cba2c441b0833f00f61b1c0c286810d26228497c407b80f2035406b80b9056e00a43a5865d000211241b0833f08de110c34388a10a6900a6000836100f2000405c881101ae030c4a582b508de0adc22c807b13fa290c014838f1ae607cc0f08695148101ee03c80010376486c05c881101ae030c03d8445056e1124221869b251a25041bf829d072a0864149813b099e262a03dc0b901aa3b648c1883b00fa007c5d680770d361b34083807a817302e403b91d7247a151428040b980021a6c36586cd06be0d8436380ef25f248f40dd8ed1017204e676c807a817302e42b4412d8a4e138c2e7405180a2044c0c7812c825f242c69e412b86c601da091ca830c4229fa08ec9a103ca261a084cfe30091041e2b5890b22fe11fc23c844303320b0c9068dcb09f9040e7108e1f0db503ee397842681e70bb40f5924304ae1fbc3ee833481e34e6c045863b153903be35886b70a01039e291933f09290366752885b0e02384445882c510d903460b581068153000405489b2818b10441ca40b983020e542108bac8163284c50a89ef13fe16b450c40af800213ea054c3211301028e3a886150ed902860008360813717c45b281e517e1023606d816907f9022e2ef80ca810f223c6c183cb077e3d72042c0fb1c5101ee0cd8197022632fa03cc00106bd01de0008a6e80eb3914725882d07160784404861c80e7070c87f4071890a139c61f406b8d060d02031c5b71e29013619e82fa805f18543ca807d05aa0a9a016ca0b09ce2862015c3b5076603543aa40278892190200ecdf11351002e2648621028d0006000800b112100060158001001600749408028803b0004005801d26a200a200ec02d0002002c01486b90056000400e800b0d36176401386c9140a284c51b835709c6121401786d7009a20440dd82b515720a6c3188543033648f4092845909462444327402f80162814509848509c6009c1ab869b1cea287c29b806306fe250440881bb151a4cbc017829713ea1c64182852c80c72814026d305151e32da023d1b914ba1efa016c02b00020074005840300524d448f7869b2502179450986151c4639d42b393650db6098450f402b8002002c201802d0056000400e800b0052002c51486bb0d364d448f78357140a138c02391e3146e068c23c881b13ea0134293852b143e1b446e5848f0a3e0dfc0a78ac509c2018c0d4836d053a0c5c15a932f11323a641a28b1a80c7347c03587e50c3e1dfc6188c7c809b157494588610fca0ad43d5836d03522f0433893ae808f179430a8e231c3a06a450f852b015228ca017c617015a2c2a016c001001600a4015801d005a002c8f1837f1452284c3548531034628dc40d818d146900b6000800b0806000400e800b00524d442f28e230352011a015c0010016100c0168001003a002c01581fb005100ae005801d005a28a41ab8a8f1c4606a40158903005d00ae00591ef260a281450f84e30055011e00591ef09c6011a016c0010016100c000801d001628a40168029001647bc0128357260a28142718a8f1a4204749c0402d801628a41ab800b005a240c0058a8f005f30046bc8c8115d234e4243802e805b002c1ab8a8f23de4c1450284e3233e287a014c2bb147100963688318800300049dc800b07ea00a40008025003a002c16b80db0ea601ea012c0012772002c1fa802d005200740008615059e4ee4012800b1c4606dc06d8a29120614e4477852b0c02287a016c02d001600049dc83f4805b00a400e80012772002c71181c11206040c6479214805701cc741402981b2000600e800100521d2c012928100c500a601280012502018c014800b0d3e0d5c547802a8053009407380018052002c51b800b0d7a00b400e83f5043a09dc1ab86bd145227d434f83f506c6240c360804d02c620dc41e883f02ea1ec438087eb000101365478ac6805b002c34f802d146a187c35e8a291206119412a402d80161af4514869f120646f42958955143d00a6014802d009a018e00583f4809b00940058a37145227d440d804d140a13c40a98a3300c6149c2958a1f1e161ea4138404d801628a420e804d125613c4502402d8052002c1fa801d004a1a6c30b86bb001628a450284f100e202b403a932b05fa10ac0168009143e0de403b92d5091e0fb4735858080ef1b4c178815f1cd901d605686170b4e2e6c794881300ed01c65148a0509e2) (ReplayFast.packedGroup 6 0x395c06c406581b2034434d806509c613e44e389c9090a0d444c9828313a6020c4e7406581a247bc4d586ab01b21a6c4ae835123ae173c4c9828308b2149c4e9818d00ca275206cc0d913a6271c59689ce81b3036465180d081b327144e7838f01b20344416862b1326019430880a513a903664e289d30656273a06bc3210049034e3f58527250903464eb8001064626aa04fc321135501d603a869b04be028203bc09f20e501d603a80772502266a03bc553133208441c88fa913461774008406580ca00a42ef8075804a0004190899080cb1a6c2a980010022478c94085df004a01ec05480a706420b4c4dd802f074a01b407683b30e4e3f8a012c987004a03444bf823712f9009603a80d1004a019436a8779000225dc1758e2b0619009603b898f01a2261c012898301a6262c2bd884b01ae00044bb40d796fe121c4bf40d380ee328c4c7407580ea328c05c4075930e262c03a93ab12e901d64c3898b0af6034403a4077930e000403b40d1868a25e4369835112ea261c05c831906fe15fc4be898b131a15ec9508c9e819f1b3c078404d823e0132065c38d02e101de35e8076818f000413f402f979a00ba053d3930ea20dea052c7010f6a1fd4976838f0aee102204fc5790c42215c42c885b0fe21fcc3808fa910fa0ee4324409b88c20e3c9604091861a000417589c080ef09ec03b408f8d7a02e203cd01f1d464e72035c3930af23ea406987f10959013e35e804e80a7117c20792c32739013e02780768037051c1d28da880330f5c520400f8036014c309800f0da205a41f08078801f014c00d801907da003a00cc0530da2184c00d825b003201ac19880798db61a0c8da406b8036014c007c25b0c26003c735842280331b443098019011d003e3098e6b001e10a202acb7b15ea07ac58940538c26014c06380550da200641f4833100d5015602a861310c50156397805480cb029c08e40558c26109c00d8053018e024424480f70cd219b405285b900aa147499f809e80ab184c213842300aa014c00d80c70122122407b86690cda02942dc80e702d617642cd812101ea03741c592cd00f21b4432285270db6032c9ae809b026a01947378e1702fe4a22032c06502160f046e2406580ca3a841e08dbc80cb087c0e582ab040a4a0c3b580651b820f0475c40cb9d1636e41e08e84818f184c1f683f3034a043c30380d10cb61cbc209407980f2006c30980530122031c245810d01960b6c39784888197006c3098053012201e4063848b021a1cbc33640c780a601e42ed861300360244052847108da11d408680da814b184c2138a55091102460b48416811f45ac28e407980a61b4430980190a3201ae03586da80a71b44309805307da006c05286db0d062e841f2824b01220fa41ea808f080a01e2047c6830e6e0084047872f0c86176c1cd8b25120a17bc2fa40a58a320062048c01b00a60fb430983e904de0f94048866d00420f5407b839b16490246047872e80a7184c36886db0d020cfc291401b8c261b4406586db115a389c02982a70542029400d872f0cd1014e02986130da21b6c45680cb01220a5407d40919c4e22b430982a3014a172c396866880a7032c30986d10a320f9402986db0d06389c1a083d5014a11d4063405381960fa41f285190122184c17c834107aa054405282a71cd6014a065d28f0196147434086e68197061c00c40c78c260a8c1538b2504ca194a05ac28d068102be35484851229028e00089c0808f187c06c4011805200440008a4b14610046014800114c2011c1908985251a28ac05186c70d66284434e8011145a02bc51780cb133e0dbc51440afa0e632440724011808e00a436386b314224a3451586cd074a138c3438689064226140578a2f20e6216442d87cd0e0206c45318a1d002227ca057c029025d028e30d86210c4a28bc6538a2c80b717dc60f404f800209ec27d4047800226e40149085000201dc13d89c080530004057802913821b2c36686c70d6226cc27189b10d3a26ec1d28485008e35948dd853d0f8a1efc3d088010f9612dc4dc8579044e12041e780cf0b55011e1c889b8805302bc014804712e61b2c36686c70d62259427189630d121a744b683a5009e25ac1a3839112de359429385371ca6259a027c029008e02bc4b986c70d6225b4365896512c625845eb87c50fea4e744b54047808e013c36586c70d62016c4fb89ef13da08cc4fa405b809e1b1c3428319009e1b1c34286cd09c61b2c175805b0496269c5058a19083607ac51b405b809e00a44ac86c70d3a1b3427186b10d96028c02d8a07028e32da051c9ff10a6284a02dc05b133218841b78a0480b704a424280c30945013e02380af13fa00a40278617087a04c4081404f815e0bac00e80af06a600a421e8da4808f011c05783ff005228e41c7843d02620e548284047809e0ffc1ca80470c2a1b2c36386b10aea016c3368df50ad1016e36386b1019600a4000847700f60b3c0518302808f1b1c34e86890d9a138c35886cb07fe02c4023850b07fe350c22c8395018e11f4221851d016a14dc06b83a500b6232c88640d7940e0e3489040c788b2000407f81050f023984789898905322632023c3ff01620e5402380c71476232c51283a501d6443a063c047141628ec46583a50e71011e1ff8461018e2814519838d008d031e4069116816b)))) (q (q (ReplayFast.packedGroup 6 0x9d2003cf0b0a8e0232001c02700563a3401680270056001c00d80030cf604c40224003804e00ac3668031000e006c3648689045a3a348f78033000600dc022c8cb2099000e10e8cd11da245fc2a880bb048a08f476c883b2086225c001904d20be40ac1558044806f04c40e7851e806703042a588cb223500c68f7802b004e263419089be80573a3401981d7006600c401581e90d9a177c003801b0d921a1433d857f00ae04c40fa902507923cda019c031005607a436685df00361b243428e8d23de00cc33d857f026207d48154033864202a44db8067136100ae01586cc806300cc36640078d9a00c40038033a3de177c4dc8321130d00c60038027146d001e013800723de26fc36486850afe3a3411686cd0b4247bc2ef806b000e1b24342869b03ea01545288086800f1b3419080070057177c012400785d6001c2bc838b004e006c36486870056165c3fc8779061a0754018843b02ca186c51f8bf713a900c61a88027134d00ae003857907160c1483f4027800e009c1c582031d1a284c013802b0a4e1b2434485310a6e28a450f856d018a1472015c02b1d1a284a015c00721fe21643f987cd00561884364869d017a0e94018887c8057009c1c58007005600cc03980890a4e11642b64033a3de26e2015c0270716001c74691ef0406308c0b78c32804f00ac8f7801b004e001c0b78033186619ec53e8c1706a6139c65b403380ee001a015c027000e3a348f780771845009e0038419000e006c364869d1d1a009c501802b00ee353a015c0c309ce3d7a013d1ef0d9a08b40038321004e006c746867b005500c61888673097100ae3228131004a0534015823d00620e9450980b1190e07ac03a4031a05a0c4480340278c8a001c1168e8d23de009c3108030804f08b43668e8d00c6009c05d4031806200cc898911f077a3e9a019c03322220f0c7c8403387760f247cd40318766350c0188033033e052c188906d20f20f1483a4031876600d410d40079d1a08b436486870d3a006c01880371a7a01740038079008e01846ab40799ac22fd429884eb0df60052023ce8d045a1b24343869d006200dc69e801b00ba001c0238465013e2852023cd3d043a1b2434e8687045a3a341b1834500fa011c23281d90c3601846af8bf718c90186275825c800f08741b18d51128a361c5f28d9100c20d4c1a28adb139a011c15780071b1d018641787c7203e280a02ec35100ba1ecc6c3405d86a201846ab8d9d0a620dda01bc01b045a47bc01b8061187a0c845af4037806208b4746803716b22d2402e834515e1017601b86c90d3a08b40188b59160a3a345a4805d06c60dfc03c405d8a62388c0d4805c806f00c41168e8d23de0c846128c3d186a2df40f4837f188200dc921407d80621b24344822d1d1a0d4c1a883450e9229a45fa8bcf171e328c6ea84eb0a62119423c854b226d01e64c68b67008e2d7a02bc6cd0bbe055403e81bd06d900c61168a070cf6006c364822d00ae19ec4b6835300621ecc4fb811b1345015e1168e8d1aae2b8c24284e70e5100c61a98236803700c400d86c90d0a08b434d81470cf6015c65191590e922bc45154057803608b44fb801b045a051c33d8031140e032c51540319d1a08b450a801b8d9a006c2ef80d280373a34018801b00ad01ae03f808506d9015e68e80771a2d00c60698d3d003601ac36486870d1208b4175805700f2280c0b780311a8234dc06f857908ba349a03cc05701a634f400d8a0302de33941748d3680af0c240698d3d0d9219ec00d869d045a258c00589312605006e03c848500ae19ec03586c90d3a08b474682eb02520c840128d3d12d6002c00d8579193101e602b867b1d1a04a44b2405780f23a340698d3d1422284c50c839100ad034e06b806a80f301e403580d71a7a28bc46581f880f308cc0b78a2880d701e48f780dd01ca04a45418e8d14ee08b409180d90d92034c34e806b14e6046c1b78a5a81cb47bc4d840dd8cf601e406c8e8d23de26cc06e89b681b308b48f789ba80f31b24342824b23de01e460b822d18323a346088c0305d2280c33d80d914e901e636486851d1a47bc12589b302521b342ef86c90d3a08b48f7807914fe302c33d80cb136d01e6094807914fa302433d80cb186501e627383a5090a15e403c8391161a088c18087ba81bb47bc0b789be81b347bc09489b081a704a453e4045880e0112066c0cd1efe08a487040cd844a16c205ac3532331027e2758b70810705a405a406580ca0094000809e80cb01949cd80d080cb274406989c501ba03644ea861301a21a9c04184e300ca273434d80e5139614ac36f885710ba1fac2ae8459139e142406689d281cb034c4e289d101b227543098e1d01a1037606989c50c36274431289d301ba1a9c38289c50c36274431289d301ba034404184e300ca273434d855d0abe116423383dd13a203644ea80d10c36271430986650bbe009431289d3010603744e7862f0c5a138c03289cd10e621c44e589c70d4e0e448d188f717461f140ce8223263a0e8c55d40dd80ca2734293852b0b3e272a069c9d10106138c03289cd08be273c42a939d05d20f4c3fb89c901a6271c03289cd08e6372c4e540d980ca10644e64083939e034403289cd010614c474689c88107271c04189d500ca30344e6408381a21b3406885df004a47bc04f406580ca) (q (ReplayFast.packedGroup 6 0x1fbc40187dd025627ac00e83d3141a003c51880051482229c2f9861b008227f400c89971436001c8d2805f00c901060c182d32566101423683d4806f04ac4f582d3003a0f4c5068005148201bc4fe80ad019201046e3401d800a290400e8253141a00dc40387ed25e628e201bc005148237b451c401d825627ac0098a0d001e28c4453801d03c20dec5218a3903d2263c16583b7053e27f40718093072614cc2728353068a0c2c50d897301a2001c01b401d825627ac0098a0d000a290451c857b01720b2c0218353068a25cc06892b3003a27f430a83930546024c9d64043800a290450686d5199e1de44fe8091256610f200eca39025627ac1ab89c114860014520857b001e28c43af86ab0ca238b49758a2706a6149c471897280270074009806505da0014019ca41230226a2009c00513520d440078081008d003e51c8033144e2834243800f087a004c4fe8005027e2902019c00f00261b440198a43008600747f1843d02620e5448e8e12808728e40078973002627f40028a4103c62832019c01313fa0014520861f147215ec64f400f8066049451c812b13d606ec00989fd000a29045068393001e024c0cb814f0086289c5d591df172d010e09589eb0376003c04981971472004c4fe8a0d072600cc5448125000a29042bd816900ca0bb40578a1b0a8236ec76e923c801f00cc0098a89072e28e44fe8a0d0726049409589eb037605d40078553000a00dc1ac8cd7197e04cc7f08f311fce00e40f48126806f27f40028a27003210345d54033800a290451c857b025627ac0dd801313fa2eb40ca8093029e00cc7398043141a0e4c0228a27003200da022c065025627ac009800f000a01142a0848f1b7648f43858edd08fa00d41b84045802627f450682ed025627ac0dd8a1b090a1aa493786f50fc21ebc22c840e808704ac4f581bb032a053c5d68093002627f40028a41269a289c00c8a0d006f0e4c3eb8b96806704ac4f581bb032a053c5d68093000a290451c857b002627f44d4801d008603449a6801911da4eb2009c00f025627ac0028a41006600dc4d48351147202ac00940378376185c8ad80ad17a63afc2878ab30de100ce007812b13d6001452088a712e60d4c21e803301a228e42bd80370c2e456c12f8a0d0262381c0f4898f128e000404989c105d60af400a8a2703521aac2438933031100de0028a41147210f44b983531352007401b4033887a00cc4d4897314720d4c0f5805480670cbc21e800f025627ac00282770c2e04c40198e751c0e28e40f4898f0596251c1508e0f123e382415584b51db236b2019c32f12e6289c0ab80330db6497c6ff4033a4c23802007c033001e04ac4f580b90e9610f2019c00f03c204ac4f5805301a200cc02287f90ef202441a9897306ae2704190874b131d00ce09589eb001e0784019897306a601563ba8090806706ec019405383c200145208a390af6082a022ca39000a29040f089191e11003e4d48351000a290451c81e1001e00de04887770fea4e7a007c9a9147204ac4f58005148210f40928351175a003c009c0f300c9003e05580951ad6138c8eb4005947204ac4f5801313fa00141a88353068a26a44b980d1015a1a5426d836b006e066a002c0050dfe215c02a86e0800b01144b9801313fa183c007861b14b200142c28a270c0a094c023801d04d205f403240478daa1de421e8090808b004c4fe860f001e04ac4f588a70daa47e43b2877923ba28340298585008a26a400e8091024a015490b861b0c0a011c1298a31156a0a2a02ac6ab0145014e52186ff10ae41cc51e40478c1e00143018a2707a63a22009c0130c2226a40078a43008e026c4b94047808e000409589eb0026184400e89a906a227043558a0d07260fac0969296808f004c30889a906a20074506839315ce0faa009c00f025627ac453801306a20d4c1a289a912e6034434a81e1122e00362c2800c8027003c52180a51059003e09589eb1472003c4d4835100a9003e0098585147a04ac4f582d3001e27f451c804714620e3c9ce80530fea024c26d80568027003c4fe8a39008e28c409589eb017218cc51e939d1fae1fd41e9801300af4ed4032400f808e28c409589eb114e003c0f0801d05a61d3c04e80c9144e01944b98a0d15ce02fa02ac0b90c6609d451e400f801e011c30686cf0a0a2b9c02a8119120e1b6c7478e6b1dd10156023812b13d602e45738a0d001e019451888a70e9e0c9451380bf12e5003e05c812b13d6229c007835106a626a41928972801f04ac4f58047146202e40078a270002270402a82eb0c1a0c3421e91c7055e040202ac77122a21e2a023c0b900aa04ac4f5804708e228e430686330002240451e89c1137a1a9c30d82eb13520dbc7588a1b1cfa253c5064055808e04ac4f5801d000226f2023ca39025627ac4fe8055147a02e416c800113824e743f787dd008e078400e809d06f60194129834505dd011e51c89fd025627ac0238a2700aa28f405c86a70af200044e082eb071e38ec02b806504162eec21e4057941a121405a8a1b0a1a25ca02ac6330171011e00089c10d560bac0238a3d13fa28e423d84871419011e4e0812b13d618cc19d4045864a02e201bc131006702b45cd40318842126a016c4150ae10036227861104d20032015c375086e0e9a013c15d110a0f1c441401b86a2) (ReplayFast.packedGroup 6 0x11e410e8363113e007c7c590a3032241aa008c479113e007c8258309218d0026023801b00320abc9cd8003004213f435980430512328c01380250022018400440278036328c0ca802f19dd004606d802500c2015c02f8010804b01141b040238032006c0018007121500860038018803b006c232800309c60e4473d87e50341005e2ae828f07a1004e00e801a801f0b2c13381ef1211002e1c684f12345001602b80050013017431e400780364e6c00184f90026002400382cb12b2003c00540078012004c00184f92736008c00389590017005c7878a0b190e281a003c0090016004c00184f92736001c1bf80cf002a00f42b58395004220347738016804318ec01040238016004c00184f92736001c182800f06fe033c00a803d0c7615ac1ca8017101a0086829904b244240fa007c305001e005e51b8a331492085a007c1eb134e2ef44d1400980160004009800309c64e6c0dd8025001e2eb40ca8027001200b41b0873d247a005c30c805b08b2182c2bb8069146e0a64519400b80520004009821d06c6154c0988a8900b205d40dd802502722044157800f048208ec00480530c321cf408980510bd604cc01c800b003f203450b400b80163cc47bc8f531ed60a0407088bc8017049c84f909d06fa3f82003c007003200d400580138bbe00a2005c00b0032001c01a80030ad606f40b9939b0025002e00c8007003e4e6c0a386a71c820db400584c9056a058200fc035000f04945d681bb249200940ca80410ae203e4003920f003e0adc0594007824a00dc00381bb00ce2eb2003c0410b9e011c00384f90035001e0008125175a06ec020857101f20094019841f0166008c00f80211ad6012422c85cf09c600dc0ca804d1022006c15a939b06c2093402d86c300c600c42bb8069146e001c5194069901a164c3fb87c72346282c14c8a06808300040928019004f486c019801b004a2eb400184f910220abc00485651db2009a01bc125037600dc1b68041008f1b4c0504041837606542e4924911520b740128bad0082011c013d18d01661e9c0134037824a06ec0ca8025175a15c4560801f1022483c01b406786da00cc07b829b250d018e283849880c3141c90640058a3e001202fc3e5000901762a3800480b705a40024057891e0012003c6a7000d01565f1805a80a7009432e404f8d664a7a01ac04f0879004628e80048013000c36b81bb2492002409c82b7002100963a58018802748f402b40118ae2154c012801300210096000818a802713e40298013006a2bb2009c01300aa00940bd85df0bba07c402bc147260a13241848c86806b13e401a80558002004c01285dd1daa015410d887a80a7015c0298ed480af13e40008013004a177402a887b047620441af4055936626ec4dc82331361014e2ee8018804f008c5768027061207c2017c02f0229011e0178108808b00bc3924043805e0b0a020c02f18a100f60179158806f00bc3304033805e1b6a018c02f0d31003e017888c801300bc36d81bb0061001600789df000a287a003c62104c500160038005001200644858002801300cc0028009071e00649cd8a2501122882019c0070012117c2308d6e800f006400280070e96000c27c8009133a2804507835100e100264f8802f000e00041b081b3143d00160028001018e0c8c13d8c2a800f001c00789de800f000400484dd000d0026002800309c6280446c835312b600240198ad7159e00f4568939b006d00f601b808b05ee2b5201bc013149d00ce000832314f100be34d801a803b4e6c00c401b809e001200cc0250027087404780190026478c0198321043a00044dd89b913620e4400d899105a6029c01780cd14ae01b2009c01d064200044df89b9002626c2019c21d00f500761908001136e0c840009281136626c409b89b880330c84051401388ca13c4103400f800226d2004c34b1081001e1918c2a800b004c003897306a610f400780090c2e04ac4f5800712e60d4c21e8005148228e436a8779012207a44c782cb0542094c68a861b0ebe189433385db14790026003897306a610f4004800f83c20152004c0091352001400e80191482001c4b98353087a0f4c0078a0d025627ac48e80370066024c1b98a430dfe348442b890d0002123c4e087bd0a3900de09589eb001e0014520845901c6060c1bd861b0a3628e2019c9fd000e25cc1a992be801327f40038131087a25cc00e800504ee025c03480d501ee4aa49c49279016e008413784c5080240a482082792071001e002800f000e020403282ed0065001e00e8a0d001e28c40028a411472001c52180090bda34c2004c037015a00741e98dc70b4e06a40048459001e28c40038a43147200f4032834515ce211a01ec00908b2003c5188005148200f45138e2f1156158201ec0ad1b8e39b408b8822806f003c0038a43147209dc095801d07a628340028a4113fa038c00c8393006e00f4068882302d222fc2478b371ac613fc48688a2807b00741e9800f141a28c41a288e91096053c3e191a5132e286a01bc57b02ea0f4c12985ed010601941a2825907b623d495f881d03da07a4424864c800f28e409589eb003a0f4c0078a0d1462001430a82d3006e1fdc3fc87b70f8e1de40038253256632bc15189fd003207840498393132e39d4041840f00ca116401e81d4800f28e401b87f70f8e))) (q (ReplayFast.packedGroup 4 0x2e009800d001628ca006c019000e1194514400b800a25ac1a9820c801300640038a0308ca004c002800906a60a6455e40098032001c5018465002608345034005803600240dd81b7035205d400184e30022010c00584fd0956001400684651d0614ac3f287e70fd21fac02587b10f561e7c38082df1706007c00d84650006138c8d18017079a008422d840f102a03a401d8099058200aa010cba919c20154671400d801200440dd80430046008444f800c804300240dd8a030022010c1c888da801b006c00481bb1406002c008800309fa001484280430046138c8d187c50f8e1ed438082df1706222c4f9899f145a103c00686950c2209a4049804f04820a8a005c0230016282a002c1b703760012005c01b001206ec0088043036e06a4011800309fa28bc002801b0006138c74187e50f56002c4fd400580b60012008c001003600240dd81a900460064032939b068a004401189bf177a26ea008c01b068a00649cd86ab002228ac51780771451004600d800309c6211c90b8465113e328c47c400980220db400487a7173500461b6801105960062008c00906da004402480fd1076066a008c019004a008c004800708f205d41ca80110266044444f801f00423e2c01f90c6804b008c004800702ea00e41ca8011000218a4010c395000e) (q (ReplayFast.packedGroup 2 0x6c00c8007000a000c485800912e2006c0048019000e000c4858a3700360064001800712160024505801b000a006400180071216002426480010026138c1c884a90f8a1fd497888d5137e269c51f82eb002a0b2c0078549230e07840e440098036006400380050006138c004800b072200740df835312d1) (ReplayFast.packedGroup 0 0x106be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41853 : (runProg 6 (evenMask 217) (s41853,get4 s41853 0) p41853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h36 h46 h52 h54 h63 h64 h76 h79 h87 h94 h95 h100 h106 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R Z7014 u52 52),(R u1 Z3 1)⟩,⟨Z926,(R (R (R Z4860 u12 12) u76 76) u106 106),Z926,Z926⟩,⟨Z1925,(R Z5437 u114 114),Z1925,Z1925⟩,⟨Z2764,Z6108,Z2764,Z2764⟩⟩,⟨⟨Z194,(R (R Z4014 u12 12) u76 76),Z7299,Z194⟩,⟨Z1082,Z4962,Z1082,Z1082⟩,⟨(R Z2082 u100 100),(R Z5575 u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2952 121),Z6370,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4346 u114 114),Z7705,(R u71 Z368 71)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z5066,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5736,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3335,Z6652,Z3335,Z3335⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4759 u12 12) u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1700 65),Z5219,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z5832,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z6832,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3829,Z7083,(R u65 Z22 65)⟩,⟨(R u28 Z972 28),(R (R Z4878 u12 12) u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1969,Z5473,Z1969,Z1969⟩,⟨(R u63 Z2830 63),(R Z6164 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z287,(R (R Z4041 u12 12) u76 76),Z7428,Z287⟩,⟨(R Z1124 u94 94),Z4984,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5610 u106 106),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6422,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4539,(R Z7815 u52 52),(R u65 Z431 65)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z5112,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R Z2345 u110 110),(R Z5761 u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3390,Z6706,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z5241 u114 114),Z1765,Z1765⟩,⟨Z2630,(R Z5858 u114 114),Z2630,Z2630⟩,⟨Z3656,(R Z6876 u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7123,(R u1 Z39 1)⟩,⟨Z1009,(R (R Z4899 u12 12) u76 76),Z1009,Z1009⟩,⟨(R u7 Z1997 7),Z5499,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6236,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4121,Z7517,(R u7 Z308 7)⟩,⟨Z1204,(R Z5018 u106 106),Z1204,Z1204⟩,⟨Z2220,Z5629,Z2220,Z2220⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6484,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4636,(R Z7851 u52 52),(R Z518 u12 12)⟩,⟨(R Z1498 u94 94),(R Z5152 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2428,(R Z5783 u106 106),Z2428,Z2428⟩,⟨Z3458,Z6745,Z3458,Z3458⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4811 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u36 Z1825 36),(R (R Z5271 u106 106) u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2652,Z5982,Z2652,Z2652⟩,⟨Z3708,Z6896,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3975 u12 12) u76 76),Z7167,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,Z4926,Z1047,Z1047⟩,⟨(R u36 Z2042 36),Z5552,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2920,Z6296,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z336 7),Z4200,Z7580,(R u7 Z336 7)⟩,⟨(R Z1230 u87 87),Z5040,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2241,(R Z5712 u106 106),Z2241,Z2241⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6532,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z624,(R (R Z4740 u12 12) u76 76),Z624,Z624⟩,⟨(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127),(R Z5179 u114 114),(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5808,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3531,Z6801,Z3531,Z3531⟩⟩,⟨⟨Z864,(R (R Z4831 u12 12) u76 76),Z864,Z864⟩,⟨Z1897,Z5290,Z1897,Z1897⟩,⟨(R (R Z2713 u100 100) u114 114),Z6036,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3757,Z6938,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,Z7050,(R u1 Z7 1)⟩,⟨Z942,(R (R (R Z4864 u12 12) u76 76) u106 106),Z942,Z942⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5458 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2770,Z6118,Z2770,Z2770⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4023 u12 12) u76 76),Z7314,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u54 54),Z4970,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2091 57),Z5581,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),Z6380,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4392,Z7798,Z387⟩,⟨(R u28 (R u26 Z1302 26) 28),Z5070,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2306,(R Z5741 u114 114),Z2306,Z2306⟩,⟨Z3353,(R Z6668 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4763 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1706,Z5226,Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R Z5839 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z6856,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,Z7090,(R u65 Z27 65)⟩,⟨(R u28 Z978 28),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1975 u110 110),Z5478,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 Z2839 63),Z6176,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z291,Z4050,Z7490,Z291⟩,⟨(R u7 Z1132 7),Z4989,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5614 u106 106),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6434,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4567 u106 106) u114 114),Z7824,(R u26 Z459 26)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R Z5121 u114 114),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨Z2402,(R Z5766 u106 106),Z2402,Z2402⟩,⟨Z3427,Z6716,Z3427,Z3427⟩⟩,⟨⟨Z758,(R (R Z4782 u12 12) u76 76),Z758,Z758⟩,⟨Z1802,(R Z5258 u106 106),Z1802,Z1802⟩,⟨(R Z2635 u52 52),Z5869,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3666,(R Z6881 u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7146,(R u65 Z62 65)⟩,⟨(R Z1018 u92 92),Z4908,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2013 71),(R Z5515 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6248,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4140,Z7543,(R u7 Z314 7)⟩,⟨Z1208,Z5025,Z1208,Z1208⟩,⟨Z2225,Z5634,Z2225,Z2225⟩,⟨(R (R Z3120 u92 92) u128 128),Z6502,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4659,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u62 Z1510 62),Z5160,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2449 u79 79),Z5792,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3472,Z6759,Z3472,Z3472⟩⟩,⟨⟨Z811,(R (R Z4817 u12 12) u76 76),Z811,Z811⟩,⟨(R u36 Z1833 36),(R Z5275 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2658,Z6000,Z2658,Z2658⟩,⟨Z3715,Z6900,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3982 u12 12) u76 76),Z7265,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,Z4932,Z1058,Z1058⟩,⟨Z2054,Z5556,Z2054,Z2054⟩,⟨(R Z2928 u128 128),Z6322,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4215 u106 106),Z7607,(R u7 Z340 7)⟩,⟨Z1235,(R Z5045 u114 114),Z1235,Z1235⟩,⟨Z2245,Z5717,Z2245,Z2245⟩,⟨Z3317,Z6614,Z3317,Z3317⟩⟩,⟨⟨Z635,(R (R Z4744 u12 12) u76 76),Z635,Z635⟩,⟨(R (R Z1630 u31 31) u64 64),Z5184,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2489,Z5814,Z2489,Z2489⟩,⟨Z3546,Z6807,Z3546,Z3546⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4835 u12 12) u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1902,Z5295,Z1902,Z1902⟩,⟨(R (R Z2718 u100 100) u114 114),Z6052,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3761,Z6952,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3820,Z7060,(R u1 Z13 1)⟩,⟨Z958,(R (R Z4869 u12 12) u76 76),Z958,Z958⟩,⟨Z1951,(R Z5464 u106 106),Z1951,Z1951⟩,⟨(R u126 Z2807 126),Z6128,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4028 u12 12) u76 76) u114 114),Z7337,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z4974,Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z5599,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2960 121),Z6390,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4445 u114 114),Z7802,(R u65 Z415 65)⟩,⟨(R u28 Z1349 28),Z5094,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5750,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3373,(R Z6682 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z689,(R (R Z4769 u12 12) u76 76),Z689,Z689⟩,⟨(R u36 Z1726 36),Z5231,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2570,Z5844,Z2570,Z2570⟩,⟨Z3642,Z6862,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,(R Z7105 u52 52),(R u65 Z31 65)⟩,⟨(R u28 Z987 28),(R (R Z4887 u12 12) u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1984 7),Z5486,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z6190,Z2848,Z2848⟩⟩,⟨⟨Z295,(R Z4083 u106 106),(R Z7499 u52 52),Z295⟩,⟨(R u7 Z1145 7),Z5008,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R Z5619 u114 114),Z2207,Z2207⟩,⟨(R u121 Z3046 121),(R Z6444 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4606,Z7829,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1455,Z5140,Z1455,Z1455⟩,⟨(R u63 Z2407 63),(R Z5772 u106 106),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3445,Z6723,Z3445,Z3445⟩⟩,⟨⟨Z782,(R (R (R Z4803 u12 12) u76 76) u106 106),Z782,Z782⟩,⟨(R Z1814 u100 100),(R Z5262 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,Z5964,Z2642,Z2642⟩,⟨Z3672,Z6886,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R Z7150 u52 52),(R u65 Z66 65)⟩,⟨(R Z1022 u92 92),Z4914,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2021 71),Z5535,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2905,Z6272,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z318 71),(R Z4167 u114 114),Z7548,(R u71 Z318 71)⟩,⟨Z1222,Z5031,Z1222,Z1222⟩,⟨Z2233,(R Z5641 u114 114),Z2233,Z2233⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6512,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z602,Z4709,Z602,Z602⟩,⟨(R u62 (R u26 Z1518 26) 62),Z5168,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5797,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3501,Z6780,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4821 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5281,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2662,Z6014,Z2662,Z2662⟩,⟨Z3733,Z6920,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z3993 u12 12) u76 76),Z7275,(R u36 Z160 36)⟩,⟨(R Z1073 u87 87),Z4952,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2070,(R Z5566 u114 114),Z2070,Z2070⟩,⟨(R u57 Z2940 57),Z6332,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4231 u114 114),Z7615,(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z5052,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2253 36),(R Z5726 u114 114),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3321,Z6626,Z3321,Z3321⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4748 u12 12) u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1663 1),Z5211,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5821,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3563,Z6814,Z3563,Z3563⟩⟩,⟨⟨Z902,(R (R Z4851 u12 12) u76 76),Z902,Z902⟩,⟨Z1911,(R Z5301 u114 114),Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),Z6080,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3776,Z6965,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,Z7070,(R u1 Z18 1)⟩,⟨(R Z968 u87 87),(R (R Z4873 u12 12) u76 76),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1960,(R Z5468 u106 106),Z1960,Z1960⟩,⟨(R Z2821 u114 114),Z6152,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z268,(R (R Z4034 u12 12) u76 76),Z7398,Z268⟩,⟨Z1115,Z4980,Z1115,Z1115⟩,⟨(R Z2131 u106 106),Z5604,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4514 u106 106),Z7811,(R u65 Z424 65)⟩,⟨(R u95 Z1385 95),Z5107,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2336,(R Z5756 u106 106),Z2336,Z2336⟩,⟨Z3384,(R Z6696 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4774 u12 12) u76 76) u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5237 u106 106),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5850,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R Z6867 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7113,Z35⟩,⟨Z1002,(R (R (R Z4892 u12 12) u76 76) u114 114),Z1002,Z1002⟩,⟨(R u7 Z1992 7),Z5491,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z6216,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z302 7),Z4106,Z7509,(R u7 Z302 7)⟩,⟨Z1195,(R Z5014 u106 106),Z1195,Z1195⟩,⟨Z2215,Z5625,Z2215,Z2215⟩,⟨(R u121 Z3059 121),Z6466,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4632,(R Z7844 u52 52),Z493⟩,⟨(R Z1472 u61 61),(R Z5148 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2415 63),(R (R Z5777 u106 106) u114 114),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3452,Z6737,Z3452,Z3452⟩⟩,⟨⟨Z799,(R (R (R Z4807 u12 12) u76 76) u114 114),Z799,Z799⟩,⟨(R u36 Z1819 36),Z5266,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2646,Z5974,Z2646,Z2646⟩,⟨Z3679,Z6890,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,Z7155,(R u65 Z70 65)⟩,⟨Z1038,Z4919,Z1038,Z1038⟩,⟨Z2030,(R Z5544 u106 106),Z2030,Z2030⟩,⟨Z2911,(R Z6286 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z329 71),Z4172,Z7554,(R u71 Z329 71)⟩,⟨Z1226,(R Z5036 u114 114),Z1226,Z1226⟩,⟨Z2237,Z5648,Z2237,Z2237⟩,⟨(R u126 Z3204 126),Z6520,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z615,(R (R Z4734 u12 12) u76 76),Z615,Z615⟩,⟨(R u95 (R (R Z1600 u79 79) u87 87) 95),Z5173,(R u95 (R (R Z1600 u79 79) u87 87) 95),(R u95 (R (R Z1600 u79 79) u87 87) 95)⟩,⟨Z2463,(R Z5803 u114 114),Z2463,Z2463⟩,⟨Z3517,Z6795,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4827 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z5286 u114 114),Z1888,Z1888⟩,⟨Z2697,(R Z6024 u52 52),Z2697,Z2697⟩,⟨Z3739,Z6931,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4000 u12 12) u76 76),Z7289,(R Z190 u100 100)⟩,⟨Z1077,Z4958,Z1077,Z1077⟩,⟨(R Z2077 u100 100),Z5570,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6348,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4240,(R Z7665 u52 52),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z5060,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2274,(R Z5732 u114 114),Z2274,Z2274⟩,⟨Z3325,Z6640,Z3325,Z3325⟩⟩,⟨⟨Z654,(R (R Z4754 u12 12) u76 76),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5215,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z5826 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z6821,Z3570,Z3570⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z4855 u12 12) u76 76),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1921,Z5308,Z1921,Z1921⟩,⟨Z2755,(R Z6096 u52 52),Z2755,Z2755⟩,⟨Z3783,Z6977,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R Z7025 u52 52),(R u1 Z4 1)⟩,⟨Z938,(R (R (R Z4861 u12 12) u76 76) u106 106),Z938,Z938⟩,⟨Z1928,(R Z5454 u106 106),Z1928,Z1928⟩,⟨Z2766,Z6110,Z2766,Z2766⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4018 u12 12) u76 76),Z7300,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1087,Z4963,Z1087,Z1087⟩,⟨Z2083,Z5577,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6372,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4350,Z7707,(R u71 Z369 71)⟩,⟨(R u26 Z1294 26),(R Z5067 u114 114),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5738 u114 114),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3337,Z6656,Z3337,Z3337⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4760 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1701 65),Z5220,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2525 57),Z5833,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3594,Z6833,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3830,Z7084,(R u65 Z23 65)⟩,⟨Z973,(R (R Z4879 u12 12) u76 76),Z973,Z973⟩,⟨(R Z1971 u110 110),(R Z5475 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u63 Z2833 63),Z6168,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z288,(R (R Z4042 u12 12) u76 76),Z7463,Z288⟩,⟨(R Z1126 u94 94),(R Z4985 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5611 u106 106) u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6424,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R Z4554 u106 106),(R Z7817 u52 52),Z436⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5117 u106 106),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R Z2346 u110 110),(R (R Z5762 u106 106) u114 114),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3422,Z6708,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4779 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1768 36),Z5242,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2631,(R Z5860 u114 114),Z2631,Z2631⟩,⟨Z3658,Z6878,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7124,(R u1 Z40 1)⟩,⟨Z1012,(R (R Z4901 u12 12) u76 76),Z1012,Z1012⟩,⟨(R u71 Z2007 71),Z5504,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6238,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4123,(R Z7520 u52 52),(R u7 Z309 7)⟩,⟨Z1205,(R Z5019 u106 106),Z1205,Z1205⟩,⟨Z2222,Z5630,Z2222,Z2222⟩,⟨Z3105,(R Z6486 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z519,(R Z4651 u114 114),Z519,Z519⟩,⟨(R u62 Z1504 62),(R Z5153 u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2429,(R Z5784 u106 106),Z2429,Z2429⟩,⟨Z3469,(R Z6746 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4813 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u36 Z1827 36),(R Z5272 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2655,Z5984,Z2655,Z2655⟩,⟨Z3710,Z6897,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3976 u12 12) u76 76),(R Z7168 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z4927 u106 106),Z1049,Z1049⟩,⟨Z2044,(R Z5553 u114 114),Z2044,Z2044⟩,⟨Z2923,Z6300,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z337 7),Z4203,Z7585,(R u7 Z337 7)⟩,⟨(R Z1231 u87 87),(R Z5042 u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2242,(R Z5713 u106 106),Z2242,Z2242⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6604,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,(R (R (R Z4741 u12 12) u76 76) u106 106),Z625,Z625⟩,⟨Z1606,(R Z5180 u114 114),Z1606,Z1606⟩,⟨(R (R Z2480 u46 46) u64 64),Z5809,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3533,Z6802,Z3533,Z3533⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1898,(R Z5292 u114 114),Z1898,Z1898⟩,⟨(R Z2714 u114 114),Z6040,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3758,Z6939,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3808,Z7054,(R u1 Z10 1)⟩,⟨Z943,(R (R (R Z4865 u12 12) u76 76) u106 106),Z943,Z943⟩,⟨(R (R Z1948 u46 46) u54 54),Z5459,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2771,Z6120,Z2771,Z2771⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4024 u12 12) u76 76),Z7326,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u54 54),Z4971,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2093 57),Z5582,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),Z6382,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4396,Z7799,(R u1 Z389 1)⟩,⟨(R u26 Z1305 26),Z5071,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2310,Z5743,Z2310,Z2310⟩,⟨Z3355,Z6672,Z3355,Z3355⟩⟩,⟨⟨Z679,(R (R Z4764 u12 12) u76 76),Z679,Z679⟩,⟨Z1712,Z5228,Z1712,Z1712⟩,⟨(R u121 Z2550 121),(R Z5840 u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3615,Z6858,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,Z7091,(R u65 Z28 65)⟩,⟨(R u28 Z981 28),(R (R Z4884 u12 12) u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1976 u110 110),(R Z5482 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u63 Z2840 63),Z6178,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z292,Z4055,Z7493,Z292⟩,⟨(R u7 Z1135 7),Z5004,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,(R Z5615 u106 106),Z2189,Z2189⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6436,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4574 u106 106),(R Z7825 u52 52),(R u26 Z460 26)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z5123,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R u63 Z2404 63),(R (R Z5768 u106 106) u114 114),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3428,Z6717,Z3428,Z3428⟩⟩,⟨⟨Z774,(R (R Z4799 u12 12) u76 76),Z774,Z774⟩,⟨Z1805,Z5259,Z1805,Z1805⟩,⟨(R Z2637 u52 52),Z5956,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3668,(R Z6883 u52 52),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,Z7147,(R u65 Z63 65)⟩,⟨Z1019,Z4910,Z1019,Z1019⟩,⟨(R u71 Z2016 71),Z5517,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6252,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4150 u106 106),(R Z7544 u52 52),(R u7 Z315 7)⟩,⟨Z1219,Z5027,Z1219,Z1219⟩,⟨Z2226,Z5636,Z2226,Z2226⟩,⟨(R Z3121 u92 92),Z6504,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4679 u114 114),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 (R u26 Z1513 26) 62),Z5165,(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5793,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3473,Z6761,Z3473,Z3473⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4818 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1836 36),Z5277,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2659,Z6004,Z2659,Z2659⟩,⟨Z3716,Z6910,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3984 u12 12) u76 76),Z7267,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u87 87),Z4933,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2058,Z5559,Z2058,Z2058⟩,⟨(R Z2929 u128 128),Z6324,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4223,Z7608,(R u7 Z341 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5047,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u36 Z2247 36),(R Z5719 u114 114),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3318,Z6620,Z3318,Z3318⟩⟩,⟨⟨Z644,(R (R (R Z4745 u12 12) u76 76) u114 114),Z644,Z644⟩,⟨(R u95 Z1640 95),Z5187,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2498,(R Z5817 u114 114),Z2498,Z2498⟩,⟨Z3547,Z6810,Z3547,Z3547⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4836 u12 12) u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1903,Z5296,Z1903,Z1903⟩,⟨Z2719,Z6056,Z2719,Z2719⟩,⟨Z3762,Z6953,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,Z7061,(R u1 Z14 1)⟩,⟨(R Z964 u87 87),(R (R (R Z4870 u12 12) u76 76) u114 114),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1953,(R Z5465 u106 106),Z1953,Z1953⟩,⟨(R u126 Z2812 126),Z6138,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z247,(R (R Z4030 u12 12) u76 76),Z7338,Z247⟩,⟨Z1106,Z4975,Z1106,Z1106⟩,⟨(R u121 Z2125 121),Z5600,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),Z6392,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4447 u114 114),(R Z7806 u52 52),(R u65 Z418 65)⟩,⟨(R u95 Z1378 95),(R Z5096 u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5753 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,(R Z6684 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4770 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1729,Z5232,Z1729,Z1729⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5845,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3644,Z6864,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7107,(R u65 Z32 65)⟩,⟨Z997,(R (R (R Z4889 u12 12) u76 76) u114 114),Z997,Z997⟩,⟨(R u7 Z1986 7),(R Z5488 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2852,Z6192,Z2852,Z2852⟩⟩,⟨⟨Z296,Z4092,Z7504,Z296⟩,⟨(R u7 Z1148 7),Z5010,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z5620,Z2210,Z2210⟩,⟨(R u121 Z3047 121),Z6448,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4607,(R Z7830 u52 52),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1464,Z5141,Z1464,Z1464⟩,⟨(R u63 Z2409 63),(R (R Z5774 u106 106) u114 114),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3446,Z6732,Z3446,Z3446⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4804 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1815 u100 100),Z5263,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2643,Z5968,Z2643,Z2643⟩,⟨Z3674,Z6887,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,Z7151,(R u65 Z67 65)⟩,⟨Z1023,(R Z4915 u114 114),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z5536 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2907,Z6276,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z319 71),(R Z4168 u114 114),Z7549,(R u71 Z319 71)⟩,⟨Z1223,Z5032,Z1223,Z1223⟩,⟨Z2234,Z5643,Z2234,Z2234⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6514,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z603,Z4711,Z603,Z603⟩,⟨(R u62 (R u26 Z1519 26) 62),Z5169,(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,⟨Z2454,Z5799,Z2454,Z2454⟩,⟨Z3503,Z6785,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4822 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5282,Z1871,Z1871⟩,⟨Z2663,Z6016,Z2663,Z2663⟩,⟨Z3735,Z6924,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3995 u12 12) u76 76),Z7284,(R Z162 u12 12)⟩,⟨Z1074,Z4955,Z1074,Z1074⟩,⟨Z2071,Z5567,Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z6334,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4233,Z7623,(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z5054,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z5727,Z2254,Z2254⟩,⟨Z3322,Z6628,Z3322,Z3322⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4749 u12 12) u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1666 1),(R Z5212 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u128 128),(R Z5823 u114 114),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3564,Z6815,Z3564,Z3564⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4852 u12 12) u76 76),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1914,Z5303,Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z6084,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3778,Z6974,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,Z7074,(R u65 Z19 65)⟩,⟨(R Z969 u87 87),(R (R Z4874 u12 12) u76 76),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1962,(R Z5469 u106 106),Z1962,Z1962⟩,⟨Z2825,Z6154,Z2825,Z2825⟩⟩,⟨⟨Z269,(R (R Z4035 u12 12) u76 76),Z7399,Z269⟩,⟨Z1118,(R Z4981 u106 106),Z1118,Z1118⟩,⟨Z2140,Z5606,Z2140,Z2140⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6404,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4516 u106 106),Z7812,(R u65 Z427 65)⟩,⟨(R u95 Z1386 95),(R Z5109 u114 114),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2339,(R Z5757 u106 106),Z2339,Z2339⟩,⟨Z3385,Z6698,Z3385,Z3385⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4775 u12 12) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5238,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2613,(R Z5853 u114 114),Z2613,Z2613⟩,⟨Z3651,Z6868,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7114,(R u1 Z36 1)⟩,⟨Z1003,(R (R Z4895 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u7 Z1993 7),Z5492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6224,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4107,Z7514,(R u7 Z304 7)⟩,⟨Z1197,(R (R Z5015 u106 106) u114 114),Z1197,Z1197⟩,⟨Z2216,(R Z5626 u114 114),Z2216,Z2216⟩,⟨(R u121 Z3060 121),Z6468,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4633,Z7845,(R Z514 u12 12)⟩,⟨(R u95 Z1484 95),(R Z5149 u106 106),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u63 Z2417 63),(R Z5779 u106 106),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3454,Z6740,Z3454,Z3454⟩⟩,⟨⟨Z800,(R (R Z4808 u12 12) u76 76),Z800,Z800⟩,⟨(R u36 Z1820 36),(R Z5268 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2647,Z5976,Z2647,Z2647⟩,⟨Z3689,Z6893,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R Z7156 u52 52),(R u65 Z71 65)⟩,⟨Z1041,Z4922,Z1041,Z1041⟩,⟨(R u36 Z2035 36),(R (R Z5545 u106 106) u114 114),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2914,(R Z6288 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4176,Z7557,(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1227,Z5037,Z1227,Z1227⟩,⟨Z2238,Z5650,Z2238,Z2238⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6522,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z618,(R (R Z4736 u12 12) u76 76),Z618,Z618⟩,⟨(R (R u95 (R Z1602 u79 79) 95) u127 127),Z5175,(R (R u95 (R Z1602 u79 79) 95) u127 127),(R (R u95 (R Z1602 u79 79) 95) u127 127)⟩,⟨Z2472,(R Z5804 u114 114),Z2472,Z2472⟩,⟨Z3519,Z6798,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4828 u12 12) u76 76) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z5287,Z1893,Z1893⟩,⟨Z2699,Z6028,Z2699,Z2699⟩,⟨Z3750,Z6932,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4010 u12 12) u76 76) u106 106),Z7293,(R (R Z191 u76 76) u100 100)⟩,⟨Z1078,Z4959,Z1078,Z1078⟩,⟨(R Z2078 u100 100),(R Z5572 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2949 121),Z6352,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4243,(R Z7671 u52 52),(R u71 Z365 71)⟩,⟨(R Z1282 u90 90),(R Z5063 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5733,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3326,Z6644,Z3326,Z3326⟩⟩,⟨⟨Z657,(R (R Z4755 u12 12) u76 76),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5216 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z5828,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3581,Z6823,Z3581,Z3581⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4856 u12 12) u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1922,Z5310,Z1922,Z1922⟩,⟨Z2757,Z6100,Z2757,Z2757⟩,⟨Z3784,Z6979,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,Z7026,(R u1 Z5 1)⟩,⟨Z940,(R (R (R (R Z4862 u12 12) u76 76) u106 106) u114 114),Z940,Z940⟩,⟨Z1931,Z5456,Z1931,Z1931⟩,⟨Z2767,Z6112,Z2767,Z2767⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4021 u12 12) u76 76),Z7308,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z4966,Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z5578,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6374,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4371,Z7713,(R u71 Z370 71)⟩,⟨(R u28 (R u26 Z1299 26) 28),Z5068,(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z5739 u114 114),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3341,Z6660,Z3341,Z3341⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4761 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1703 65),Z5222,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z5835,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,Z6834,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,Z7087,(R u65 Z25 65)⟩,⟨(R u28 Z975 28),(R (R Z4880 u12 12) u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1972 u110 110),Z5476,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u63 Z2836 63),Z6172,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z289,(R (R Z4043 u12 12) u76 76),(R Z7484 u52 52),Z289⟩,⟨(R Z1127 u94 94),Z4987,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2160 u58 58),(R Z5612 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3022 57),Z6428,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R Z4563 u106 106),(R Z7821 u52 52),Z440⟩,⟨(R u28 Z1403 28),Z5119,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2347,(R Z5764 u106 106),Z2347,Z2347⟩,⟨Z3424,Z6713,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4780 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1773 36),Z5243,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2632,Z5863,Z2632,Z2632⟩,⟨Z3663,(R Z6879 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R Z7126 u52 52),(R u1 Z41 1)⟩,⟨Z1015,Z4904,Z1015,Z1015⟩,⟨(R u71 Z2010 71),(R Z5511 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,Z6240,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z311 7),Z4124,Z7539,(R u7 Z311 7)⟩,⟨Z1206,Z5022,Z1206,Z1206⟩,⟨Z2223,(R Z5632 u114 114),Z2223,Z2223⟩,⟨(R Z3118 u128 128),(R Z6488 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z535,Z4656,Z535,Z535⟩,⟨(R u62 (R u26 Z1507 26) 62),(R Z5155 u106 106),(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨Z2432,(R Z5786 u106 106),Z2432,Z2432⟩,⟨Z3470,Z6756,Z3470,Z3470⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4815 u12 12) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u36 Z1829 36),(R Z5273 u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2656,Z5986,Z2656,Z2656⟩,⟨Z3712,Z6898,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3978 u12 12) u76 76),Z7169,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z4929,Z1054,Z1054⟩,⟨(R u36 Z2047 36),Z5554,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2925 u128 128),Z6304,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4211,(R Z7586 u52 52),(R u7 Z338 7)⟩,⟨(R Z1232 u87 87),(R Z5043 u114 114),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2243,(R Z5714 u106 106),Z2243,Z2243⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6608,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z631,(R (R Z4742 u12 12) u76 76),Z631,Z631⟩,⟨(R u28 Z1617 28),(R Z5181 u114 114),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2485,Z5811,Z2485,Z2485⟩,⟨Z3534,Z6803,Z3534,Z3534⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4833 u12 12) u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1899,Z5293,Z1899,Z1899⟩,⟨(R (R Z2715 u100 100) u114 114),Z6044,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3759,Z6947,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3809,Z7055,(R u1 Z11 1)⟩,⟨Z945,(R (R (R Z4866 u12 12) u76 76) u106 106),Z945,Z945⟩,⟨(R (R Z1949 u46 46) u54 54),Z5460,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z6124,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4026 u12 12) u76 76) u114 114),Z7335,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u54 54),Z4972,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2095 57),Z5584,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),Z6384,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4399 u114 114),Z7800,(R u1 Z392 1)⟩,⟨(R (R u26 Z1313 26) u58 58),Z5091,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5747,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3357,Z6674,Z3357,Z3357⟩⟩,⟨⟨Z680,(R (R Z4765 u12 12) u76 76),Z680,Z680⟩,⟨(R u36 Z1723 36),(R Z5229 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2551 121),(R Z5841 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,Z6859,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,Z7100,(R u65 Z29 65)⟩,⟨Z982,(R (R Z4885 u12 12) u76 76),Z982,Z982⟩,⟨Z1977,Z5484,Z1977,Z1977⟩,⟨(R u63 Z2842 63),Z6180,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z293,Z4056,Z7496,Z293⟩,⟨(R u7 Z1139 7),Z5005,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z5617,Z2194,Z2194⟩,⟨(R u57 Z3032 57),Z6440,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4575 u106 106),Z7827,(R (R Z487 u76 76) u90 90)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5125,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2405,(R Z5770 u106 106),Z2405,Z2405⟩,⟨Z3430,Z6719,Z3430,Z3430⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4800 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1808,Z5260,Z1808,Z1808⟩,⟨(R Z2638 u52 52),Z5958,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3670,Z6884,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,Z7148,(R u65 Z64 65)⟩,⟨(R Z1020 u92 92),(R Z4911 u106 106),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2018 71),Z5518,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6264,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4154,Z7545,(R u7 Z316 7)⟩,⟨Z1220,Z5029,Z1220,Z1220⟩,⟨Z2228,(R Z5639 u114 114),Z2228,Z2228⟩,⟨(R (R Z3123 u92 92) u128 128),Z6506,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4683 u114 114),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u62 Z1515 62),(R Z5166 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5794,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3498,Z6764,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4819 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5278,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2660,Z6008,Z2660,Z2660⟩,⟨Z3719,Z6918,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3990 u12 12) u76 76),Z7271,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1071 u87 87),Z4934,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2059,Z5561,Z2059,Z2059⟩,⟨(R Z2930 u128 128),Z6328,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4224,Z7613,(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5048,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2248,Z5723,Z2248,Z2248⟩,⟨Z3319,(R Z6622 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4746 u12 12) u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5188,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5819,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3550,Z6811,Z3550,Z3550⟩⟩,⟨⟨(R u26 Z884 26),(R (R (R Z4849 u12 12) u76 76) u106 106),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1905,(R Z5298 u114 114),Z1905,Z1905⟩,⟨Z2735,Z6060,Z2735,Z2735⟩,⟨Z3763,Z6954,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z7068,(R u1 Z15 1)⟩,⟨(R Z966 u87 87),(R (R Z4871 u12 12) u76 76),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1954,(R Z5466 u106 106),Z1954,Z1954⟩,⟨(R u126 Z2813 126),Z6148,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z265,(R (R Z4031 u12 12) u76 76),Z7377,Z265⟩,⟨Z1108,Z4976,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z5601,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R Z6394 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4454,Z7808,(R u65 Z421 65)⟩,⟨(R u95 Z1379 95),Z5102,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2332,(R Z5754 u106 106),Z2332,Z2332⟩,⟨Z3378,Z6688,Z3378,Z3378⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4771 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z5233,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5847,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3645,Z6865,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7110,(R u65 Z33 65)⟩,⟨Z999,(R (R (R Z4890 u12 12) u76 76) u114 114),Z999,Z999⟩,⟨(R u7 Z1987 7),Z5489,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2854,Z6208,Z2854,Z2854⟩⟩,⟨⟨Z297,Z4104,Z7506,Z297⟩,⟨Z1182,(R Z5012 u106 106),Z1182,Z1182⟩,⟨Z2212,Z5621,Z2212,Z2212⟩,⟨(R u121 Z3048 121),Z6452,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4624,(R Z7832 u52 52),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5142 u114 114),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2411 63),(R (R Z5775 u106 106) u114 114),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3449,Z6733,Z3449,Z3449⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4805 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1816 u100 100),Z5264,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2644,Z5970,Z2644,Z2644⟩,⟨Z3675,Z6888,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7153,(R u65 Z68 65)⟩,⟨Z1027,Z4917,Z1027,Z1027⟩,⟨(R u71 Z2023 71),Z5537,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2908,Z6280,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z322 71),Z4170,(R Z7550 u52 52),(R u71 Z322 71)⟩,⟨Z1224,Z5033,Z1224,Z1224⟩,⟨Z2235,Z5645,Z2235,Z2235⟩,⟨(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),Z6516,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z606,Z4714,Z606,Z606⟩,⟨(R u62 Z1520 62),Z5170,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2459,Z5800,Z2459,Z2459⟩,⟨Z3505,Z6793,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4823 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z5283,Z1876,Z1876⟩,⟨Z2664,Z6020,Z2664,Z2664⟩,⟨Z3737,Z6925,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z3996 u12 12) u76 76),Z7286,(R Z188 u76 76)⟩,⟨(R Z1075 u87 87),(R Z4956 u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2072,Z5568,Z2072,Z2072⟩,⟨(R u57 Z2946 57),Z6340,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4236,Z7624,(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z5058,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2256 36),Z5728,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3323,Z6632,Z3323,Z3323⟩⟩,⟨⟨Z652,(R (R Z4751 u12 12) u76 76),Z652,Z652⟩,⟨(R u1 Z1672 1),Z5213,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5824 u114 114),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3566,(R Z6816 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R (R (R Z4853 u12 12) u76 76) u114 114),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1919,Z5304,Z1919,Z1919⟩,⟨(R (R Z2743 u54 54) u61 61),Z6086,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3780,Z6975,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,Z7075,(R u65 Z20 65)⟩,⟨Z970,(R (R Z4876 u12 12) u76 76),Z970,Z970⟩,⟨Z1963,(R Z5470 u106 106),Z1963,Z1963⟩,⟨Z2826,Z6158,Z2826,Z2826⟩⟩,⟨⟨Z270,(R (R Z4036 u12 12) u76 76),Z7403,Z270⟩,⟨Z1121,Z4982,Z1121,Z1121⟩,⟨Z2145,(R Z5608 u106 106),Z2145,Z2145⟩,⟨Z3018,Z6408,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4530 u114 114),(R Z7813 u52 52),(R u65 Z428 65)⟩,⟨(R Z1391 u92 92),Z5110,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2342 u110 110),(R Z5758 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3386,Z6700,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4776 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5239,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2625,(R Z5854 u114 114),Z2625,Z2625⟩,⟨Z3653,(R Z6872 u52 52),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7116 u52 52),(R u1 Z37 1)⟩,⟨Z1006,(R (R Z4896 u12 12) u76 76),Z1006,Z1006⟩,⟨(R u7 Z1995 7),(R Z5494 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2874 u87 87),(R Z6226 u52 52),(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u7 Z305 7),Z4108,Z7515,(R u7 Z305 7)⟩,⟨Z1198,(R Z5016 u106 106),Z1198,Z1198⟩,⟨Z2217,Z5627,Z2217,Z2217⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),Z4634,Z7847,(R Z515 u12 12)⟩,⟨(R u95 Z1485 95),(R Z5150 u106 106),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u63 Z2420 63),(R Z5780 u106 106),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3455,Z6741,Z3455,Z3455⟩⟩,⟨⟨Z804,(R (R Z4809 u12 12) u76 76),Z804,Z804⟩,⟨(R u36 Z1822 36),(R Z5269 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2649,Z5978,Z2649,Z2649⟩,⟨Z3696,Z6894,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,Z3885,Z7158,Z87⟩,⟨Z1044,Z4923,Z1044,Z1044⟩,⟨Z2038,(R Z5547 u106 106),Z2038,Z2038⟩,⟨Z2916,Z6292,Z2916,Z2916⟩⟩,⟨⟨Z334,Z4195,Z7560,Z334⟩,⟨Z1228,Z5038,Z1228,Z1228⟩,⟨Z2239,(R Z5710 u106 106),Z2239,Z2239⟩,⟨(R u63 Z3228 63),Z6524,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z620,(R (R Z4737 u12 12) u76 76),Z620,Z620⟩,⟨(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127),Z5176,(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5805 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3524,Z6799,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4829 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z5288,Z1894,Z1894⟩,⟨Z2701,Z6030,Z2701,Z2701⟩,⟨Z3752,Z6933,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4011 u12 12) u76 76) u106 106),Z7294,(R (R Z192 u76 76) u100 100)⟩,⟨Z1079,(R Z4960 u114 114),Z1079,Z1079⟩,⟨(R Z2079 u100 100),(R Z5573 u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2950 121),Z6356,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4244,Z7673,(R u71 Z366 71)⟩,⟨(R u28 (R u26 Z1289 26) 28),Z5064,(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5734,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3328,(R Z6646 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z663,(R (R Z4757 u12 12) u76 76),Z663,Z663⟩,⟨(R u65 Z1695 65),Z5217,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),Z5829,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z6827 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z4857 u12 12) u76 76),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1923,(R Z5433 u106 106),Z1923,Z1923⟩,⟨Z2758,Z6104,Z2758,Z2758⟩,⟨Z3786,(R Z6980 u52 52),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,Z7046,(R u1 Z6 1)⟩,⟨Z941,(R (R (R Z4863 u12 12) u76 76) u106 106),Z941,Z941⟩,⟨Z1937,Z5457,Z1937,Z1937⟩,⟨Z2769,Z6114,Z2769,Z2769⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4022 u12 12) u76 76),Z7312,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u54 54),(R Z4969 u106 106),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2089 57),Z5579,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6376,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R Z4383 u106 106),(R Z7728 u52 52),Z386⟩,⟨(R u28 (R u26 Z1300 26) 28),Z5069,(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨Z2295,(R Z5740 u114 114),Z2295,Z2295⟩,⟨Z3351,Z6664,Z3351,Z3351⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4762 u12 12) u76 76) u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1704 65),Z5224,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z5838 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z6837 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,Z7088,(R u65 Z26 65)⟩,⟨Z976,(R (R Z4881 u12 12) u76 76),Z976,Z976⟩,⟨(R Z1974 u110 110),Z5477,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2838,Z6174,Z2838,Z2838⟩⟩,⟨⟨Z290,(R (R Z4044 u12 12) u76 76),Z7487,Z290⟩,⟨(R Z1128 u94 94),Z4988,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5613 u106 106),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6432,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4566 u106 106) u114 114),Z7823,(R u26 Z450 26)⟩,⟨(R u28 (R u26 Z1405 26) 28),Z5120,(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨Z2401,(R Z5765 u106 106),Z2401,Z2401⟩,⟨Z3425,Z6715,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4781 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z5245,Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z5864,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3665,Z6880,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,Z7145,(R u1 Z45 1)⟩,⟨(R Z1017 u92 92),Z4907,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2012 71),Z5514,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,Z6244,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z312 7),Z4130,Z7541,(R u7 Z312 7)⟩,⟨Z1207,(R Z5023 u114 114),Z1207,Z1207⟩,⟨Z2224,Z5633,Z2224,Z2224⟩,⟨(R (R Z3119 u92 92) u128 128),Z6492,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4658,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u62 Z1509 62),Z5157,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2438,(R Z5790 u114 114),Z2438,Z2438⟩,⟨Z3471,Z6757,Z3471,Z3471⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R (R Z4816 u12 12) u76 76) u106 106),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u36 Z1831 36),(R Z5274 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2657,Z5988,Z2657,Z2657⟩,⟨Z3713,(R Z6899 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3980 u12 12) u76 76),Z7207,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R Z4931 u114 114),Z1056,Z1056⟩,⟨(R u36 Z2048 36),Z5555,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2926 u128 128),Z6308,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4214 u106 106),Z7605,(R u7 Z339 7)⟩,⟨(R Z1233 u87 87),(R Z5044 u114 114),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u36 Z2244 36),(R Z5715 u106 106),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),Z6612,(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z632,(R (R Z4743 u12 12) u76 76),Z632,Z632⟩,⟨(R u28 Z1623 28),Z5183,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2487,Z5812,Z2487,Z2487⟩,⟨Z3545,(R Z6804 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z877,(R (R Z4834 u12 12) u76 76),Z877,Z877⟩,⟨Z1900,Z5294,Z1900,Z1900⟩,⟨(R (R Z2716 u100 100) u114 114),Z6048,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3760,Z6951,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,Z7056,(R u1 Z12 1)⟩,⟨Z952,(R (R Z4868 u12 12) u76 76),Z952,Z952⟩,⟨(R (R Z1950 u46 46) u54 54),Z5462,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6126,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4027 u12 12) u76 76) u114 114),Z7336,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z4973 u114 114),Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z5598 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2959 121),Z6386,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4407,(R Z7801 u52 52),(R u1 Z398 1)⟩,⟨Z1341,(R Z5092 u106 106),Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),Z5748,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,Z6680,Z3372,Z3372⟩⟩,⟨⟨Z683,(R (R Z4766 u12 12) u76 76),Z683,Z683⟩,⟨(R u36 Z1724 36),Z5230,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2556 u114 114),Z5843,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3620,(R Z6861 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,Z7103,(R u65 Z30 65)⟩,⟨(R u28 Z984 28),(R (R Z4886 u12 12) u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1981 7),Z5485,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2843 63),Z6188,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z294,Z4068,Z7498,Z294⟩,⟨(R u7 Z1141 7),Z5007,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z5618,Z2198,Z2198⟩,⟨(R u57 Z3034 57),(R Z6442 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4582 u106 106),(R Z7828 u52 52),(R (R Z488 u76 76) u106 106)⟩,⟨Z1447,(R Z5138 u106 106),Z1447,Z1447⟩,⟨Z2406,(R Z5771 u106 106),Z2406,Z2406⟩,⟨Z3443,Z6720,Z3443,Z3443⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4802 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1813 u100 100),Z5261,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2640,Z5960,Z2640,Z2640⟩,⟨Z3671,Z6885,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,Z7149,(R u65 Z65 65)⟩,⟨(R Z1021 u92 92),Z4913,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2019 71),Z5519,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6268,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4160,Z7547,(R u7 Z317 7)⟩,⟨Z1221,(R Z5030 u114 114),Z1221,Z1221⟩,⟨Z2232,(R Z5640 u114 114),Z2232,Z2232⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6508,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z599,Z4693,Z599,Z599⟩,⟨(R u62 Z1516 62),Z5167,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5796 u114 114),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3500,Z6779,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5280,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2661,Z6012,Z2661,Z2661⟩,⟨Z3722,Z6919,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3991 u12 12) u76 76),Z7273,Z141⟩,⟨(R Z1072 u87 87),Z4935,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2064,Z5562,Z2064,Z2064⟩,⟨(R u57 Z2939 57),Z6330,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4227,Z7614,(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z5051,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2250 36),Z5725,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3320,(R Z6624 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4747 u12 12) u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1659,Z5208,Z1659,Z1659⟩,⟨(R (R Z2503 u110 110) u128 128),Z5820,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3551,Z6813,Z3551,Z3551⟩⟩,⟨⟨Z891,(R (R Z4850 u12 12) u76 76),Z891,Z891⟩,⟨Z1908,(R Z5299 u114 114),Z1908,Z1908⟩,⟨Z2738,Z6076,Z2738,Z2738⟩,⟨Z3775,Z6964,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z7069,(R u1 Z17 1)⟩,⟨Z967,(R (R Z4872 u12 12) u76 76),Z967,Z967⟩,⟨Z1957,(R (R Z5467 u106 106) u114 114),Z1957,Z1957⟩,⟨(R u126 Z2818 126),Z6150,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R (R Z4032 u12 12) u76 76),Z7387,Z267⟩,⟨Z1114,Z4977,Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R Z5602 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z6396 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4455,(R Z7810 u52 52),(R u65 Z422 65)⟩,⟨(R u95 Z1384 95),(R Z5105 u106 106),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2334,(R (R Z5755 u106 106) u114 114),Z2334,Z2334⟩,⟨Z3382,(R Z6694 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4773 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5236,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5848,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,Z6866,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7112,(R u65 Z34 65)⟩,⟨Z1000,(R (R (R Z4891 u12 12) u76 76) u114 114),Z1000,Z1000⟩,⟨(R u7 Z1990 7),Z5490,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,Z6212,Z2857,Z2857⟩⟩,⟨⟨Z298,Z4105,Z7507,Z298⟩,⟨Z1193,(R Z5013 u106 106),Z1193,Z1193⟩,⟨Z2213,Z5623,Z2213,Z2213⟩,⟨(R u121 Z3058 121),Z6464,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4627 u114 114),Z7843,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5144,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 Z2413 63),(R (R Z5776 u106 106) u114 114),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3451,Z6734,Z3451,Z3451⟩⟩,⟨⟨Z798,(R (R Z4806 u12 12) u76 76),Z798,Z798⟩,⟨Z1817,Z5265,Z1817,Z1817⟩,⟨Z2645,Z5972,Z2645,Z2645⟩,⟨Z3677,Z6889,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,Z7154,(R u65 Z69 65)⟩,⟨Z1032,Z4918,Z1032,Z1032⟩,⟨Z2024,Z5539,Z2024,Z2024⟩,⟨Z2910,Z6284,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z326 71),Z4171,Z7551,(R u71 Z326 71)⟩,⟨Z1225,Z5034,Z1225,Z1225⟩,⟨Z2236,Z5647,Z2236,Z2236⟩,⟨(R u126 Z3197 126),Z6518,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z609,(R (R Z4733 u12 12) u76 76),Z609,Z609⟩,⟨(R u95 Z1580 95),(R Z5172 u114 114),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2461,(R Z5802 u114 114),Z2461,Z2461⟩,⟨Z3506,Z6794,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4824 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z5285,Z1879,Z1879⟩,⟨Z2665,(R Z6022 u52 52),Z2665,Z2665⟩,⟨Z3738,Z6926,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z3998 u12 12) u76 76),Z7287,(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,Z4957,Z1076,Z1076⟩,⟨Z2076,Z5569,Z2076,Z2076⟩,⟨(R u57 Z2947 57),(R Z6342 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4239,Z7627,(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z5059,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2259 36),Z5730,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3324,Z6636,Z3324,Z3324⟩⟩,⟨⟨Z653,(R (R Z4753 u12 12) u76 76),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5214,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z5825 u114 114),Z2507,Z2507⟩,⟨Z3568,Z6818,Z3568,Z3568⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4854 u12 12) u76 76),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1920,Z5307,Z1920,Z1920⟩,⟨(R (R Z2744 u54 54) u61 61),Z6092,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3782,Z6976,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,Z7078,(R u65 Z21 65)⟩,⟨Z971,(R (R (R Z4877 u12 12) u76 76) u114 114),Z971,Z971⟩,⟨Z1966,(R Z5471 u106 106),Z1966,Z1966⟩,⟨(R u63 Z2827 63),(R Z6162 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z286,(R (R Z4038 u12 12) u76 76),Z7426,Z286⟩,⟨(R Z1123 u94 94),Z4983,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,(R Z5609 u106 106),Z2151,Z2151⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6420,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4531 u114 114),Z7814,(R u65 Z430 65)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z5111,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨(R Z2344 u110 110),(R Z5759 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3388,(R Z6704 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4777 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),Z5240,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨Z2626,(R Z5855 u114 114),Z2626,Z2626⟩,⟨Z3654,Z6874,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,Z7120,(R u1 Z38 1)⟩,⟨Z1008,(R (R Z4898 u12 12) u76 76),Z1008,Z1008⟩,⟨(R u7 Z1996 7),(R Z5495 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6232,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4111,Z7516,(R u7 Z306 7)⟩,⟨Z1203,(R Z5017 u106 106),Z1203,Z1203⟩,⟨Z2219,Z5628,Z2219,Z2219⟩,⟨(R u28 Z3081 28),Z6476,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z517 u12 12),Z4635,Z7850,(R Z517 u12 12)⟩,⟨(R u95 Z1487 95),(R (R Z5151 u106 106) u114 114),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2423,(R Z5781 u106 106),Z2423,Z2423⟩,⟨Z3456,Z6743,Z3456,Z3456⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4810 u12 12) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u36 Z1823 36),(R Z5270 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2651,Z5980,Z2651,Z2651⟩,⟨Z3707,Z6895,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3974 u12 12) u76 76),Z7163,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z4924,Z1046,Z1046⟩,⟨(R u36 Z2041 36),Z5551,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2917,Z6294,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z335 7),Z4199,(R Z7566 u52 52),(R u7 Z335 7)⟩,⟨(R Z1229 u87 87),Z5039,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2240,(R (R Z5711 u106 106) u114 114),Z2240,Z2240⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6528 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4738 u12 12) u76 76),Z621,Z621⟩,⟨(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127),(R Z5178 u114 114),(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5807,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3528,Z6800,Z3528,Z3528⟩⟩,⟨⟨Z859,(R (R Z4830 u12 12) u76 76),Z859,Z859⟩,⟨Z1895,Z5289,Z1895,Z1895⟩,⟨Z2710,Z6032,Z2710,Z2710⟩,⟨Z3756,Z6934,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4012 u12 12) u76 76) u106 106),Z7295,(R (R Z193 u76 76) u100 100)⟩,⟨Z1081,Z4961,Z1081,Z1081⟩,⟨(R Z2081 u100 100),(R Z5574 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2951 121),Z6360,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4334,Z7675,(R u71 Z367 71)⟩,⟨(R u28 (R u26 Z1290 26) 28),Z5065,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5735,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3331,(R Z6648 u52 52),Z3331,Z3331⟩⟩,⟨⟨Z664,(R (R (R Z4758 u12 12) u76 76) u106 106),Z664,Z664⟩,⟨(R u65 Z1698 65),Z5218,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),Z5830,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3591,Z6831,Z3591,Z3591⟩⟩,⟨⟨Z917,(R (R (R Z4859 u12 12) u76 76) u106 106),Z917,Z917⟩,⟨Z1924,Z5435,Z1924,Z1924⟩,⟨Z2761,Z6106,Z2761,Z2761⟩,⟨Z3787,Z6986,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41853 ok41853)
