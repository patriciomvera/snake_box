import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s40258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162431) (lf 6272640672762163413028) (lf 57349)) (node (lf 864779649745649808) (lf 1026926274868150283) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1613893) (lf 1026915279752052780) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1103500667773452336) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 3473761) (lf 855785096081817648) (lf 1663115)) (node (lf 1400875) (lf 1117015861950873696) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 125351439925300) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 7674584199774221926408) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 9328558104) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 105558888153112) (lf 16040452263) (lf 16040452263)) (node (lf 15101206733) (lf 119852807929940) (lf 15101206733) (lf 15101206733)) (node (lf 1693419988264583256) (lf 6051252709085342334988) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120409073868947) (lf 94567328809004) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559213) (lf 864776896133988380) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1103490769484300296) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 972878684648833046) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 3227975) (lf 8191147092427720228900) (lf 1204359)) (node (lf 12013838499) (lf 1117004867103031372) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 102260219002932) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616103) (lf 1103512763877933126) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7526974222789667537028) (lf 3441003) (lf 909831590682116158) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 136347495776267) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495239061920055308) (lf 1008908577555529786) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317522141232) (lf 7305676339897124077576) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 5704491027) (lf 119856096296984) (lf 5704491027) (lf 5704491027)) (node (lf 105564995961004) (lf 119852807913496) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308436063486623812) (lf 125351439925332) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105581) (lf 8560081960708442816524) (lf 2105581) (lf 2105581))) (node (node (lf 103914654638221) (lf 5637570571) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 1035913683047989276) (lf 12819325103) (lf 12819325103)) (node (lf 15101321423) (lf 101165405528090) (lf 15101321423) (lf 15101321423)) (node (lf 3424537) (lf 6272613645666841002010) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 7453277330577507614758) (lf 2483134469)) (node (lf 29140078338053) (lf 136347495596039) (lf 29140078338053) (lf 29140078338053)) (node (lf 14564335815) (lf 1116998268757737524) (lf 14564335815) (lf 14564335815)) (node (lf 9076870068535266394310) (lf 7674476113383164837896) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302673) (lf 3252619) (lf 936859785516154954) (lf 1302673)) (node (lf 130303739125901) (lf 864785690750451736) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 981890277923520576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395718072385586) (lf 7453340364479616499720) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86871553228934) (lf 136348770959384) (lf 86871553228934) (lf 86871553228934)) (node (lf 3422871575) (lf 1117012562409111576) (lf 3422871575) (lf 3422871575)) (node (lf 66526426882073) (lf 1117019159478976598) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577847487) (lf 8560009908611962896406) (lf 16577847487) (lf 16577847487))) (node (node (lf 4228112407) (lf 7113965575) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 94563771777068) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212121) (lf 1103509463061299236) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326241) (lf 7453250302382673575962) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122439) (lf 3342681) (lf 8560172046994641551398) (lf 1122439)) (node (lf 1035923583015338118) (lf 1008926172627337306) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874766020804) (lf 119852807929908) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 991337) (lf 6051252706886319079432) (lf 991337) (lf 991337))) (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 125351036878872) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1116998268758081600) (lf 14966989007) (lf 14966989007)) (node (lf 958517) (lf 6493929530858903093260) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 1035913683047514123) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 774704904928591900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 1117015860944126048) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227907) (lf 7674611229068567592982) (lf 3227907) (lf 3227907))) (node (node (lf 53328528777241) (lf 1026922978950807610) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 9150449846254446313516) (lf 4765294659) (lf 4765294659)) (node (lf 9445746396616225063072) (lf 1044926381270302758) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3391797) (lf 7969741125347505913888) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 7305658340891777351716) (lf 155655)) (node (lf 1008911880453079184) (lf 1116998269764829248) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042086981) (lf 8412697176895033917484) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604253569890156580) (lf 134703329247300) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 936849889374634032) (lf 80999653353768227677749252)) (node (lf 58827831861283) (lf 1035953265466703883) (lf 58827831861283) (lf 58827831861283)) (node (lf 927853687049044106) (lf 136347495776308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927727) (lf 6494001586253917896712) (lf 7449927727) (lf 7449927727))) (node (node (lf 188435) (lf 102263909990424) (lf 188435) (lf 188435)) (node (lf 4362477615) (lf 1035933474257109016) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322190992) (lf 7114244180) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775325369) (lf 7969714092754625363980) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043618172539877081226) (lf 1035922479140667403) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592315) (lf 8486421093999130017820) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034775) (lf 1103512759717183496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 7305766419586253045782) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3195211) (lf 1044936279626416164) (lf 1335435)) (node (lf 15235080355) (lf 119852807913483) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 1026922976333217844) (lf 56630687883331) (lf 56630687883331)) (node (lf 65428391780423) (lf 1103512765085892696) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 139275) (lf 3285391) (lf 1044939579503476798) (lf 139275)) (node (lf 24741897609229) (lf 837755296490422296) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 9150566947541339553850) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 7969786148149640167432) (lf 958547) (lf 958547))) (node (node (lf 5704458245) (lf 125353386082328) (lf 5704458245) (lf 5704458245)) (node (lf 105564995944592) (lf 7114227736) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 136347495776340) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007261) (lf 999900281742016524) (lf 2007261) (lf 2007261))) (node (node (lf 990895282853224602) (lf 119852807651335) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738356162593) (lf 9150566931048665137180) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 1103472079396962336) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 6272631660065350516762) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 8781442903887011250214) (lf 4630814725)) (node (lf 125905692565637) (lf 123154362794070) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253833) (lf 1008918473160097844) (lf 14564253833) (lf 14564253833)) (node (lf 9076870068535266164902) (lf 6124994647185017716744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433739) (lf 3449251) (lf 999913478834339920) (lf 1433739)) (node (lf 130304007577741) (lf 981879282806915096) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 105560230494272) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 7674728314962298044424) (lf 2007219) (lf 2007219))) (node (node (lf 86871553228934) (lf 85765396856843) (lf 86871553228934) (lf 86871553228934)) (node (lf 1396180759832051750) (lf 1117015860944044056) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 66526963769369) (lf 9150593986731289870426) (lf 66526963769369) (lf 66526963769369)) (node (lf 140753999085758) (lf 828752501456273430) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10805829783) (lf 136347495333895) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171361) (lf 1035922479140732972) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490649) (lf 1103478676869480486) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162411) (lf 7010555466210603302938) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3473755) (lf 8560226090190170095654) (lf 1122313)) (node (lf 3288653861) (lf 119853881704459) (lf 3288653861) (lf 3288653861)) (node (lf 1044953874766020744) (lf 7114244148) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16712016101) (lf 7010483398720960593928) (lf 16712016101) (lf 16712016101))) (node (node (lf 5435957257) (lf 9060122635) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 864793387331960856) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1035940071327039564) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7674521151578461880332) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 1116978478555529244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 85767544537116) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 1103458883646619656) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 7231916392896497319958) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293649) (lf 102263641948218) (lf 53330676293649) (lf 53330676293649)) (node (lf 5570617411) (lf 8265060173910305767468) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 1103490771766001706) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 7674638256163890004000) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8560036937906308562980) (lf 548883)) (node (lf 2885984291) (lf 112159514853452) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 8412724198492798189612) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130307497435301) (lf 118759604838488) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293082253) (lf 3506533) (lf 7453340386469849055280) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 1117018061242564708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 9150503897146556252218) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 7674593206973476683784) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403111059) (lf 112155286503435) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 112155958018072) (lf 401453) (lf 401453)) (node (lf 6107619411) (lf 1035947767908483156) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360888) (lf 828753600296828940) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946378253) (lf 102263641554996) (lf 1946378253) (lf 1946378253)) (node (lf 4362592287) (lf 981870486714220572) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001951) (lf 134702523580428) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 7674755344256643710998) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3391821) (lf 8560226089090658467876) (lf 1597603)) (node (lf 1351717) (lf 123151745449995) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 918839882200645684) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 108203214782563847118569510) (lf 6051162634893771505672) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 647185) (lf 3457393) (lf 972885284000301124) (lf 647185)) (node (lf 11068262641749675245580) (lf 981870486713761816) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301381) (lf 1035930175990972474) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 891813890416492552) (lf 974931) (lf 974931))) (node (node (lf 5704687621) (lf 126453166161944) (lf 5704687621) (lf 5704687621)) (node (lf 3557187619) (lf 125351037157400) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 1026943867054456918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1810621) (lf 7969930265536739541004) (lf 1810621) (lf 1810621))) (node (node (lf 1302559) (lf 123154362794036) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 9150611967044938924060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 1103473179177041956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 7010510430214329516058) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 909828290939273254) (lf 11074117765)) (node (lf 125355399856260) (lf 126452897726550) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027366537) (lf 1117004865827602484) (lf 14027366537) (lf 14027366537)) (node (lf 66527500755045) (lf 7674521149379438624776) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 3187075) (lf 1071975470918910040) (lf 1695879)) (node (lf 8707709976289488486564) (lf 1116987273641295896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 1116998268757917760) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7969930263337716285448) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 864776894657298443) (lf 18143619768329) (lf 18143619768329)) (node (lf 1573049) (lf 126450951569432) (lf 1573049) (lf 1573049)) (node (lf 12691900407449987481624) (lf 1035947768177016922) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 2105593) (lf 828753600967917590) (lf 2105593) (lf 2105593))) (node (node (lf 12819095707) (lf 864793392096739386) (lf 12819095707) (lf 12819095707)) (node (lf 141300197630113) (lf 837764095804915756) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709890896033) (lf 1103486373450989606) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 972878684917268506) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3211615) (lf 7010555475006696325162) (lf 1138699)) (node (lf 7046832167) (lf 1026943869403299936) (lf 7046832167) (lf 7046832167)) (node (lf 58829174317131) (lf 1035947767908483124) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355992209000575549514) (lf 8191075019440519381000) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 9731940489) (lf 85763786211339) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 981886979388424216) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1117004865827684428) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 6272586616372495335436) (lf 974951) (lf 974951))) (node (node (lf 87421711769747) (lf 94561490010123) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221098) (lf 1026906483658752028) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 747672312786239496) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211529) (lf 7969786155846221561878) (lf 3211529) (lf 3211529))) (node (node (lf 87046201075363972919787536) (lf 918839882200645639) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 981879282807242796) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 134702523875376) (lf 7181459491) (lf 7181459491)) (node (lf 3473719) (lf 909828290536620064) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 7010555471708161441828) (lf 1204357)) (node (lf 3422904355) (lf 1035940071326973963) (lf 3422904355) (lf 3422904355)) (node (lf 15369543875) (lf 1026915280154820652) (lf 15369543875) (lf 15369543875)) (node (lf 9003074083391570215076) (lf 134706147819630) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479093893) (lf 3424615) (lf 7969930285327948841008) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 1117019160485757030) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1026922976333430842) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047094321) (lf 8781397851398063046664) (lf 7047094321) (lf 7047094321))) (node (node (lf 14161240211) (lf 9328820248) (lf 14161240211) (lf 14161240211)) (node (lf 532529) (lf 1035940071326973976) (lf 532529) (lf 532529)) (node (lf 14698569875) (lf 1035951066443415636) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 8560036924712169029644) (lf 1007707) (lf 1007707))) (node (node (lf 103914654638235) (lf 112159246352436) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691405471) (lf 85769021194268) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393488019486) (lf 1103478675795738646) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211543) (lf 8191327228716233981974) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73733) (lf 3178833) (lf 7969759143044550311974) (lf 73733)) (node (lf 3557138469) (lf 126452897726548) (lf 3557138469) (lf 3557138469)) (node (lf 14027382981) (lf 1008911876090232884) (lf 14027382981) (lf 14027382981)) (node (lf 128108608413863) (lf 828739306377019400) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647199) (lf 3391859) (lf 972886383511928902) (lf 647199)) (node (lf 97318390292645) (lf 85769020735512) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 8412634137495366893632) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007667) (lf 999900281473581064) (lf 1007667) (lf 1007667))) (node (node (lf 5838675991) (lf 9329000472) (lf 5838675991) (lf 5838675991)) (node (lf 12550824083) (lf 1008926169741606936) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 1035953265466703958) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248936159) (lf 828750302432985110) (lf 17248936159) (lf 17248936159))) (node (node (lf 6375612447) (lf 125353654517812) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421857) (lf 837764092583641132) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457315872) (lf 1103490771363348516) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178785) (lf 8560036932408750424090) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 3178841) (lf 1044936279760633894) (lf 73735)) (node (lf 319523) (lf 136348502523990) (lf 319523) (lf 319523)) (node (lf 15638143185) (lf 125351037141044) (lf 15638143185) (lf 15638143185)) (node (lf 8121032807) (lf 5903651732698609958920) (lf 8121032807) (lf 8121032807))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 7969930296323065118788) (lf 7600842271574581133446)) (node (lf 8707709976289488437388) (lf 5637570584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 1008911876761583680) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 5682272791614206427148) (lf 2007157) (lf 2007157))) (node (node (lf 5972959257) (lf 85771235786780) (lf 5972959257) (lf 5972959257)) (node (lf 16644571321) (lf 7527046286976412385308) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 1026943867457142880) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 7969741119849947774998) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966841503) (lf 102260219002891) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595480224) (lf 864785692227010604) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8302034753247350751392) (lf 1103496269055787046) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457325) (lf 8560027928508030550048) (lf 3457325) (lf 3457325)))) (node (node (node (lf 614411) (lf 3342687) (lf 936849888971980842) (lf 614411)) (node (lf 7046733833) (lf 123154362876000) (lf 7046733833) (lf 7046733833)) (node (lf 58829979607107) (lf 1035951066443415604) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 6493992579054663139336) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715081) (lf 94567328481304) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 102261695397912) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 8486529206778466173004) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023655) (lf 7453178237092054122508) (lf 2023655) (lf 2023655))) (node (node (lf 120407060603027) (lf 918828887084204043) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 7527109337371195686940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305051) (lf 134702523547656) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 882806692101259286) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893777) (lf 105562176667712) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 94565114216492) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1103490772168654896) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 1044936279357980704) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 6494001601647080685604) (lf 90117)) (node (lf 1008894837821505680) (lf 1035933476472012864) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 46734412128323) (lf 1035922479141011500) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604255219359170628) (lf 1103503966308384816) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1155085) (lf 3490145) (lf 882806693846089776) (lf 1155085)) (node (lf 32438747504683) (lf 1117015860944044043) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221763) (lf 1117018059967332404) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960551) (lf 7969732104954111623176) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027202705) (lf 102258473893895) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 981890277923356696) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 123151745466452) (lf 14027432081) (lf 14027432081)) (node (lf 1693419988130267224) (lf 6125039685380314759180) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6862900449933387776138) (lf 981879282806915083) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559197) (lf 864776897476165660) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 1103496267042521096) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 999900282413105174) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3260743) (lf 8560081973902582349860) (lf 1335431)) (node (lf 15235063971) (lf 9060401236) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 102260353220660) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 936859781019861066) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046280383705464964) (lf 3457387) (lf 936853188446388286) (lf 7527046280383705464964)) (node (lf 1417261) (lf 136348770959466) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1116994970223034426) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657385142991847472) (lf 828759097586614280) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5704687635) (lf 123154362794008) (lf 5704687635) (lf 5704687635)) (node (lf 97318457409680) (lf 123151745450008) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 1117018059967332436) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105565) (lf 882806691430170636) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682637) (lf 9328820276) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 85769021210652) (lf 12819325087) (lf 12819325087)) (node (lf 15101321375) (lf 909811794976522266) (lf 15101321375) (lf 15101321375)) (node (lf 3162395) (lf 828750302701420570) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 7674638259462424887334) (lf 4630618117)) (node (lf 55528894341157) (lf 136348502523988) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077639) (lf 112155823800372) (lf 15638077639) (lf 15638077639)) (node (lf 9076870068535266394278) (lf 8559919828922833928200) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 3375481) (lf 972888582535184458) (lf 1433745)) (node (lf 103915728511141) (lf 918828887084204056) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 1008911876090396736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 7969849198544423469064) (lf 2023669) (lf 2023669))) (node (node (lf 86871553228934) (lf 774704906874748956) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228177943) (lf 1026943867054456856) (lf 4228177943) (lf 4228177943)) (node (lf 66526963769429) (lf 136347495776342) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577716415) (lf 6125057705276382412822) (lf 16577716415) (lf 16577716415))) (node (node (lf 6375596055) (lf 9060565044) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744817) (lf 981879282806980652) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212113) (lf 1044925281758674980) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408169) (lf 7674611231267590848538) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1237127) (lf 3359067) (lf 7969885243834116915238) (lf 1237127)) (node (lf 126455045701766) (lf 1026940568519524363) (lf 126455045701766) (lf 126455045701766)) (node (lf 972891882010476680) (lf 123151745466420) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 136904835916005) (lf 6125039683181291503624) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 126450682724376) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 112155958083660) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 828744804203675660) (lf 2040053) (lf 2040053))) (node (node (lf 32437673631771) (lf 85770967531548) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751532957843482) (lf 9150359765465805717532) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388194831515674) (lf 9150621013826612281444) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260675) (lf 7969759134248457289750) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293661) (lf 1035930177937129530) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 918828887621337132) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1103512761730449446) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 8560036935707285307424) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3473729) (lf 7674593222366639472676) (lf 548871)) (node (lf 1008911880453062800) (lf 1116998268757737483) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 46734412128261) (lf 8486484153190006341676) (lf 46734412128261) (lf 46734412128261)) (node (lf 13134604255219358924836) (lf 134703463465030) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 972878686393663536) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 125351439925259) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982156300426) (lf 9150449853951027707962) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61030076833839) (lf 828753600028393480) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 221203) (lf 105562176487448) (lf 221203) (lf 221203)) (node (lf 401455) (lf 105560230330392) (lf 401455) (lf 401455)) (node (lf 1728595) (lf 136347495612500) (lf 1728595) (lf 1728595)) (node (lf 141303956185273) (lf 828752500785184780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 94565113888779) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 918820093004709916) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034767) (lf 1103472078054785036) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 7453367393773962166294) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3244363) (lf 7969849213937586257956) (lf 1597579)) (node (lf 12013887651) (lf 119856096297044) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512300269574) (lf 1035930175722176564) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808136231) (lf 1103512766159634536) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139271) (lf 3375473) (lf 1071961177267748926) (lf 139271)) (node (lf 26941055082509) (lf 918820090991050776) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9150593969139103825978) (lf 112713566560397) (lf 112713566560397)) (node (lf 958515) (lf 8191147077034557440008) (lf 958515) (lf 958515))) (node (node (lf 5704687641) (lf 125353654517784) (lf 5704687641) (lf 5704687641)) (node (lf 1466419) (lf 136347495596056) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1008926169741606998) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007229) (lf 1044936278015803404) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615939724) (lf 119855827861556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028272) (lf 1008892085552283676) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 1103473178908606496) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 6493992588950267789338) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 855785095410728998) (lf 9463472261)) (node (lf 94569074278532) (lf 123151745466379) (lf 94569074278532) (lf 94569074278532)) (node (lf 15637995657) (lf 1026932871938015284) (lf 15637995657) (lf 15637995657)) (node (lf 9076870067985174806694) (lf 6493929528659879837704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 3473785) (lf 1044949475108126800) (lf 1695883)) (node (lf 103915460010125) (lf 1008900880973791256) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1116998268757901376) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 8560172030501967134728) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 85771235524636) (lf 2214797335) (lf 2214797335)) (node (lf 1396180759832051734) (lf 1035953265466703896) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 12691792317210438565912) (lf 8486529214475047567450) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 140753998954686) (lf 7969732112650693017622) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 12819112095) (lf 136348502523956) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 94565113954348) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025179297) (lf 101166210785318) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195179) (lf 855785094605422618) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1677860873) (lf 3490139) (lf 8191327237512327004198) (lf 1677860873)) (node (lf 2617548809) (lf 1117012563415990362) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874766004360) (lf 136347495612468) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 136355080093924) (lf 7305631303900850290696) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288604689) (lf 136348770959367) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 918836583665713176) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 112157300260940) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 8559964867118130970636) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 1116978477548142603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 85767678754844) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 675614719150833672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7305703369191469744150) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 102263910383674) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6644359235) (lf 918828889097732140) (lf 6644359235) (lf 6644359235)) (node (lf 6913024067) (lf 1103503965905731626) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 7969786161343779700768) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 828755800930730020) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1008918476045942860) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565910645915652) (lf 8486511174787770613804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041039229124) (lf 122058139721822) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112710479126669) (lf 3539301) (lf 8560145030894435418160) (lf 112710479126669)) (node (lf 102816082665643) (lf 126450951569419) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 102260353433658) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944145) (lf 7969741112153366380552) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013723795) (lf 112159514787864) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 981896874993221656) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107586627) (lf 119853881704532) (lf 6107586627) (lf 6107586627)) (node (lf 9445854497302812229816) (lf 7010510422517748121612) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214830093) (lf 102263909990452) (lf 2214830093) (lf 2214830093)) (node (lf 4228341807) (lf 1008892084881096732) (lf 4228341807) (lf 4228341807)) (node (lf 12913153249393756520526) (lf 1103512759985618956) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3277077) (lf 8560199059796312801302) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 8191327236412815376420) (lf 7158066364012550996100)) (node (lf 3557072931) (lf 123154631229524) (lf 3557072931) (lf 3557072931)) (node (lf 13893165251) (lf 105558753935412) (lf 13893165251) (lf 13893165251)) (node (lf 135805726957799) (lf 6124949611188743929864) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 253963) (lf 3482023) (lf 999906881764573252) (lf 253963)) (node (lf 1351106279510458380) (lf 1008892084880637976) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 1116994970223198266) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 909828288926007304) (lf 974899) (lf 974899))) (node (node (lf 10182836931263069306884) (lf 7113736199) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 483379) (lf 126450683002904) (lf 483379) (lf 483379)) (node (lf 103367511405016791359471638) (lf 1035951066443415638) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153055660864929980) (lf 8559982887014198624278) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 2214846491) (lf 123154631229492) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 1035913683316555804) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287299617) (lf 1103478676735262756) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473693) (lf 7305658335394219212826) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 936849888703545382) (lf 13221601413)) (node (lf 1026915284114751620) (lf 126450683002891) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143173) (lf 5772050484) (lf 15638143173) (lf 15638143173)) (node (lf 7047274597) (lf 7969669054559328321544) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433759) (lf 3219847) (lf 1044957171689521246) (lf 1433759)) (node (lf 8707655931444491223180) (lf 102258474123288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 8412697187890150195264) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 8560226073697495678984) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233367) (lf 918820094950866972) (lf 48930482233367) (lf 48930482233367)) (node (lf 16644571321) (lf 1117019159478976536) (lf 16644571321) (lf 16644571321)) (node (lf 16711950553) (lf 9150621008329054142554) (lf 16711950553) (lf 16711950553)) (node (lf 2105569) (lf 7231871356900223533078) (lf 2105569) (lf 2105569))) (node (node (lf 14966579355) (lf 918836583665713163) (lf 14966579355) (lf 14966579355)) (node (lf 7121298999747529801888) (lf 9150422824656682041388) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123709622460577) (lf 1103489671985922086) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375405) (lf 1044936278955327514) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106507) (lf 3244383) (lf 7453277332776530870314) (lf 106507)) (node (lf 7046750217) (lf 1026943867054456843) (lf 7046750217) (lf 7046750217)) (node (lf 58829979623499) (lf 119853881704500) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355992209000575549482) (lf 8560009900915381501960) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 10805715085) (lf 85771235328024) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 1008908577555300376) (lf 11879702695) (lf 11879702695)) (node (lf 6510223439) (lf 981896876067078220) (lf 6510223439) (lf 6510223439)) (node (lf 974935) (lf 828747003226963980) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 94567328546860) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 1035913683047710748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 1103473177297993736) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227913) (lf 8191147084731138834454) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910173) (lf 918839882200645643) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 1008900880974118956) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 101166881923120) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 936849888300892192) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 7305703376888051138596) (lf 1335429)) (node (lf 6644129827) (lf 112157300195339) (lf 6644129827) (lf 6644129827)) (node (lf 125907840311491) (lf 9150611975841031946284) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041038983332) (lf 1103512763743715396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3457383) (lf 8560226095687728234544) (lf 112711552835717)) (node (lf 783720904639398026) (lf 1117019159478976523) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495239061920104516) (lf 1035930175722389562) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317522337872) (lf 6494019600652427411464) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 945853788618670227) (lf 9060401176) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106114751783085) (lf 112157300195352) (lf 106114751783085) (lf 106114751783085)) (node (lf 119860928987282) (lf 123152416637012) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007675) (lf 828755799320117260) (lf 1007675) (lf 1007675))) (node (node (lf 121506840682651) (lf 112155286732811) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575611) (lf 1116978477548601372) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195727) (lf 134702523662358) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 8560289131788860375062) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 828759099599880230) (lf 2483101701)) (node (lf 6778363941) (lf 126450682986507) (lf 6778363941) (lf 6778363941)) (node (lf 14564253893) (lf 1026926274868150324) (lf 14564253893) (lf 14564253893)) (node (lf 131407143526599) (lf 7010393326728413020168) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 3424627) (lf 999907981276201030) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1116978477548142616) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 918839884214009920) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 1044936277747367944) (lf 811091) (lf 811091))) (node (node (lf 5838659603) (lf 136347495104519) (lf 5838659603) (lf 5838659603)) (node (lf 102266595197074) (lf 1026940568519524376) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106603545) (lf 125351439925334) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248936127) (lf 7305631311597431685142) (lf 17248936127) (lf 17248936127))) (node (node (lf 2080595991) (lf 126452897726516) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 864785690750517292) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457250336) (lf 1103496268921569316) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211553) (lf 6494019610548032061466) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3211609) (lf 1071957877524906022) (lf 188423)) (node (lf 385063) (lf 136348770959446) (lf 385063) (lf 385063)) (node (lf 14564335753) (lf 126450682986548) (lf 14564335753) (lf 14564335753)) (node (lf 8121032805) (lf 828747002958528520) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187857) (lf 3441021) (lf 8560226106682844512324) (lf 1187857)) (node (lf 1433647) (lf 5771788312) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 9150593972437638709312) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 6051207673089068548108) (lf 991349) (lf 991349))) (node (node (lf 5972893705) (lf 85770967367708) (lf 5972893705) (lf 5972893705)) (node (lf 1531963) (lf 774704903452196892) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 9150612004428334268512) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 8191102048734865047574) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 102263641784378) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 8043645201829859950636) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9445746397716005191840) (lf 1103500667102363686) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506477) (lf 6494001599448057430048) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1155211) (lf 3375457) (lf 1044936280029069354) (lf 1155211)) (node (lf 7046832137) (lf 123152416636939) (lf 7046832137) (lf 7046832137)) (node (lf 99739700883462732043010058) (lf 123152416636980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 828752500516749320) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 3489857543) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1116994970222805016) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 9150611993433217990732) (lf 14027448525) (lf 14027448525)) (node (lf 2039929) (lf 7969687071156861091852) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 94563637493767) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559227) (lf 837755298235498524) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 101164197568520) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 891813891356016662) (lf 3195149) (lf 3195149))) (node (node (lf 123705863938193) (lf 981890280943468608) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 1116987273641623596) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 909823889604427824) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473723) (lf 7969885240535582031904) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 828753601907441700) (lf 155653)) (node (lf 1008911880453079196) (lf 1035933474257109003) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55530505150531) (lf 1116987273641639980) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134604255219359170596) (lf 1103509463866605616) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 42333143932933) (lf 3514795) (lf 891813893100847152) (lf 42333143932933)) (node (lf 58827831877675) (lf 1117015862219309152) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 126450951569460) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960527) (lf 8191093033839028895752) (lf 7449960527) (lf 7449960527))) (node (node (lf 7674638256168252833928) (lf 102263641554968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 1008911876090232856) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 125351037157460) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456473) (lf 6493974566855176880140) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043492070650799079562) (lf 1008900880973791243) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 9150449837458353291292) (lf 12684992669) (lf 12684992669)) (node (lf 1008927827197264028) (lf 1103500665089097736) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3211535) (lf 1044936278686892054) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3342663) (lf 909828290805055524) (lf 1597575)) (node (lf 11476983971) (lf 5772050443) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 981886979388424244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808365639) (lf 972891876976427088) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7527046286980976582794) (lf 3506539) (lf 972881985465417790) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 774704900767711256) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 8412697184591615311930) (lf 121510062301387) (lf 121510062301387)) (node (lf 202317119488048) (lf 7010555456314998652936) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 3557007385) (lf 123151744958475) (lf 3557007385) (lf 3557007385)) (node (lf 864788446912544912) (lf 125351037141016) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317923927) (lf 126450951569492) (lf 65427317923927) (lf 65427317923927)) (node (lf 2105533) (lf 909828289194442764) (lf 2105533) (lf 2105533))) (node (node (lf 846764701413228684) (lf 9060401204) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864796144299262110) (lf 1116978477548617756) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070927) (lf 909811795379175450) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 7453205266386399789082) (lf 3195163) (lf 3195163)))) (node (node (node (lf 303109) (lf 3391829) (lf 7969786164642314584102) (lf 303109)) (node (lf 55528894275589) (lf 136347495596043) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027382921) (lf 112155958018100) (lf 14027382921) (lf 14027382921)) (node (lf 8781695141208057757862) (lf 5903633718300100444168) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695889) (lf 3408249) (lf 1044946176573243466) (lf 1695889)) (node (lf 97318390243469) (lf 94563637493784) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1026926274868314176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 8560145008904202862600) (lf 2007267) (lf 2007267))) (node (node (lf 10134634630) (lf 774704900767711243) (lf 10134634630) (lf 10134634630)) (node (lf 7986274327) (lf 1035951066443415576) (lf 7986274327) (lf 7986274327)) (node (lf 53332287332377) (lf 8486511200076538052698) (lf 53332287332377) (lf 53332287332377)) (node (lf 16040845503) (lf 6272631657866327261206) (lf 16040845503) (lf 16040845503))) (node (node (lf 6375858207) (lf 7113965579) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744801) (lf 1008900880973856812) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025212065) (lf 1103512761596231716) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457321) (lf 8191120065332397817882) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1368199) (lf 3391835) (lf 8560181054193896308774) (lf 1368199)) (node (lf 126455515504774) (lf 1035947770123173978) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044949476048404616) (lf 125351037157428) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638257893) (lf 6493974564656153624584) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731785) (lf 9059893259) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 7113965592) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1008918473160163404) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 7231799293808627335180) (lf 2007269) (lf 2007269))) (node (node (lf 32437539397651) (lf 85769020735499) (lf 32437539397651) (lf 32437539397651)) (node (lf 11585104749883086422042) (lf 837755296490618908) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350219) (lf 1117018059967381604) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326211) (lf 828759098526138390) (lf 3326211) (lf 3326211))) (node (node (lf 53328528744465) (lf 1035930175722176523) (lf 53328528744465) (lf 53328528744465)) (node (lf 6644342851) (lf 918828887755554860) (lf 6644342851) (lf 6644342851)) (node (lf 6913040483) (lf 101166479269930) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 7231916398394055458848) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 7969741127546529169444) (lf 155659)) (node (lf 1335331) (lf 1116998270033264704) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 981879283881033772) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307766132901) (lf 134704134553680) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 999900284157935664) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 1117018059967332359) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981896882577490058) (lf 918836584202731578) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040911055) (lf 7010510420318724866056) (lf 16040911055) (lf 16040911055))) (node (node (lf 417811) (lf 105557411430411) (lf 417811) (lf 417811)) (node (lf 4362477615) (lf 1116998268757737496) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 1008926169741606996) (lf 5839167571) (lf 5839167571)) (node (lf 136904835801273) (lf 6272640659568023879692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214830107) (lf 1116987273641295883) (lf 2214830107) (lf 2214830107)) (node (lf 35738356244511) (lf 9150503880653881835548) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034719) (lf 1103473177566429196) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178773) (lf 7674728322658879438870) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3342667) (lf 7969885242734605287460) (lf 1335443)) (node (lf 15235113123) (lf 123151745449991) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 102261695397940) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798886) (lf 5682227753418909384712) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 253969) (lf 3408241) (lf 909834889216999492) (lf 253969)) (node (lf 11068262641749675245580) (lf 85767544340504) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793849485) (lf 1026922976736215098) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007735) (lf 8560081958509419560968) (lf 1007735) (lf 1007735))) (node (node (lf 5704491013) (lf 126452897726488) (lf 5704491013) (lf 5704491013)) (node (lf 434227) (lf 119852807929880) (lf 434227) (lf 434227)) (node (lf 52232641372183) (lf 119853881704534) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 7453376395475658784780) (lf 1941725) (lf 1941725))) (node (node (lf 990895282651873420) (lf 119852807651339) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 175926223028256) (lf 9150593952646429409308) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018385) (lf 1103478676466827296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375389) (lf 6272640667264605274138) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 882806693175001126) (lf 11074084997)) (node (lf 125355869642914) (lf 125353386082390) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564335813) (lf 1035940071326974004) (lf 14564335813) (lf 14564335813)) (node (lf 1908841) (lf 828744803935240200) (lf 1908841) (lf 1908841))) (node (node (lf 1302663) (lf 3506553) (lf 999917876880851032) (lf 1302663)) (node (lf 130303739076749) (lf 1026915279751708696) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 1008911876090413120) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7674737322161552801800) (lf 2023635) (lf 2023635))) (node (node (lf 1677910025) (lf 837755301658050588) (lf 1677910025) (lf 1677910025)) (node (lf 1396180759026647062) (lf 125351439925272) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 12691900403601495457816) (lf 1026940568922259546) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 140753462083774) (lf 8560027923010472411158) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 14966595743) (lf 136347495333899) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 1116987273641361452) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 134702523793446) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 909828290133966874) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 8560262118987189125158) (lf 9739988966106397196292)) (node (lf 7046750245) (lf 1117012562409111563) (lf 7046750245) (lf 7046750245)) (node (lf 1663051) (lf 1008926169741606964) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 7674566185375712411656) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 85763786211335) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 102260219002904) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1117004865827668044) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 6051225687487578062860) (lf 991351) (lf 991351))) (node (node (lf 85232590957989897477251082) (lf 1116978478823964700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 981870486713958428) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1103469878763061256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 7453277321781414592534) (lf 3383707) (lf 3383707))) (node (node (lf 87046200935750735069642768) (lf 1116994970222805003) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 9150503889449974857772) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 1103512761998884906) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 8560081971703559094304) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 7010528450110397169700) (lf 1106053)) (node (lf 3422871587) (lf 1026932871938015243) (lf 3422871587) (lf 3422871587)) (node (lf 11953940565911115702276) (lf 1008900881645305900) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9003074085041039229092) (lf 134705745166440) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552868493) (lf 3359079) (lf 8191246178216592326704) (lf 112711552868493)) (node (lf 102815948431523) (lf 126453166194790) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 981886979388637242) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449944113) (lf 8191102041038283653128) (lf 7449944113) (lf 7449944113))) (node (node (lf 14161207443) (lf 9060384792) (lf 14161207443) (lf 14161207443)) (node (lf 4362477613) (lf 1008918473160097816) (lf 4362477613) (lf 4362477613)) (node (lf 6107586579) (lf 1117012562409111636) (lf 6107586579) (lf 6107586579)) (node (lf 9445854496202495295672) (lf 7305658327697637818380) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1279039888305635340) (lf 105562176487476) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732417495893935505438) (lf 1026906483659014172) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 105784551419033653416149022) (lf 1103472078725873686) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326229) (lf 7969930271034297679894) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3490125) (lf 6494019617145101828134) (lf 1089541)) (node (lf 29140078338083) (lf 125353386082388) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503843527) (lf 105558888153140) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777095) (lf 6272523563778688778248) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647179) (lf 3506545) (lf 1044942878038360132) (lf 647179)) (node (lf 1351104630041640972) (lf 1026906483658555416) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 918839882737614912) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007715) (lf 936849886690279432) (lf 1007715) (lf 1007715))) (node (node (lf 10182981046451145162756) (lf 9060565016) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 417827) (lf 7114244120) (lf 417827) (lf 417827)) (node (lf 1777753) (lf 123152416637014) (lf 1777753) (lf 1777753)) (node (lf 17249001695) (lf 6125039690877872898070) (lf 17249001695) (lf 17249001695))) (node (node (lf 2214846487) (lf 125351036878855) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421881) (lf 9150620974244193681436) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457315920) (lf 134702523777060) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 7453232287984164061210) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 972878685722574886) (lf 13221798021)) (node (lf 125355869642884) (lf 126453166162006) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564237449) (lf 119852807913524) (lf 14564237449) (lf 14564237449)) (node (lf 8121032807) (lf 8191029983444245594120) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695903) (lf 3375485) (lf 1071984267011932264) (lf 1695903)) (node (lf 8707709976289488486540) (lf 105557411659800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 981890278997311552) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346057) (lf 85770967351324) (lf 48929945346057) (lf 48929945346057)) (node (lf 16644571321) (lf 136347495776280) (lf 16644571321) (lf 16644571321)) (node (lf 16644833497) (lf 1117012562409242714) (lf 16644833497) (lf 16644833497)) (node (lf 2105537) (lf 7305658333195195957270) (lf 2105537) (lf 2105537))) (node (node (lf 12819095703) (lf 918836587893719098) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545776) (lf 7527136367765052981292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345375905) (lf 1103490771497566246) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391789) (lf 6125057710773940551712) (lf 3391789) (lf 3391789)))) (node (node (node (lf 221195) (lf 3277151) (lf 7674638261661448142890) (lf 221195)) (node (lf 3288637449) (lf 1035951068658057312) (lf 3288637449) (lf 3288637449)) (node (lf 58829174300739) (lf 1117012562409111604) (lf 58829174300739) (lf 58829174300739)) (node (lf 13355992209000575352874) (lf 6125057697579801018376) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 11879456909) (lf 94567060045848) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 1026922976333217816) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 9150566957436944203852) (lf 6510223437) (lf 6510223437)) (node (lf 2040055) (lf 7010456379322219577356) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 837764092583575563) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844155546) (lf 85769020932124) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 747672313188892680) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 8560081966206000955414) (lf 3260681) (lf 3260681))) (node (node (lf 123705863954589) (lf 105562176651328) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 1026915279752036396) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 855780694075883568) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 972878685319921696) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 7453277329477995986980) (lf 1597573)) (node (lf 11208532131) (lf 1117004865827602439) (lf 11208532131) (lf 11208532131)) (node (lf 15369609413) (lf 1116987273641803820) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 1103496271203270726) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3359083) (lf 8191327243009885143088) (lf 112711552966797)) (node (lf 837765199746654346) (lf 1117019160754192486) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1495239061920104460) (lf 102261695610938) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317522337840) (lf 828755799051681800) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 5704458259) (lf 119855827861528) (lf 5704458259) (lf 5704458259)) (node (lf 106114751766673) (lf 1117004865827602456) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933445) (lf 1117015860944044116) (lf 5704933445) (lf 5704933445)) (node (lf 25502367860) (lf 7453250294686092181516) (lf 25502367860) (lf 25502367860))) (node (node (lf 103914386186381) (lf 112159514787892) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 1008892084881113116) (lf 12953575599) (lf 12953575599)) (node (lf 15101321435) (lf 101165137092630) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 6051252716781923729434) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 7010555472807673069606) (lf 4630585349)) (node (lf 3557072901) (lf 7114227723) (lf 3557072901) (lf 3557072901)) (node (lf 15637995717) (lf 1035933474257109044) (lf 15637995717) (lf 15637995717)) (node (lf 135805726941383) (lf 7231754255613330292744) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 3473779) (lf 1044943977549987910) (lf 1187979)) (node (lf 130304007577771) (lf 94561490010136) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 9150503900445091135552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 1071957875511640072) (lf 811059) (lf 811059))) (node (node (lf 5838725143) (lf 136348502523928) (lf 5838725143) (lf 5838725143)) (node (lf 1387172460461703204) (lf 1035947767908483096) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769431) (lf 1117018059967332438) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248805055) (lf 7674566193072293806102) (lf 17248805055) (lf 17248805055))) (node (node (lf 4228112411) (lf 126450682724363) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 918828887084269612) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738332016672) (lf 1103500666968145956) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244321) (lf 7010528444612839030810) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3227993) (lf 8560145025396877279270) (lf 319495)) (node (lf 843815) (lf 1008926172358901850) (lf 843815) (lf 843815)) (node (lf 15638077577) (lf 7114227764) (lf 15638077577) (lf 15638077577)) (node (lf 860261) (lf 7010456377123196321800) (lf 860261) (lf 860261))) (node (node (lf 1140957193) (lf 3473789) (lf 7969930297422576746566) (lf 1140957193)) (node (lf 3288719403) (lf 119852807651352) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1026926275271098432) (lf 14027448523) (lf 14027448523)) (node (lf 958565) (lf 6124994649384040972300) (lf 958565) (lf 958565))) (node (node (lf 48930482233353) (lf 981870486713761803) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 8043555121041219354652) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 1035951066711900256) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162371) (lf 8560036930209727168534) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293663) (lf 981886979388424203) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602263833815416992) (lf 8412580083304722071596) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005126304) (lf 1103503965637296166) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522861) (lf 828753601639006240) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1269899) (lf 3408225) (lf 7674728333653995716650) (lf 1269899)) (node (lf 1333122667527847972) (lf 123154631311456) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 99740291179273090748661770) (lf 1117015860944044084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 7010501413119470108680) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940553) (lf 9060122648) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 918839882200645656) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 9150621000632472748108) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872496543863466164312) (lf 8559982881516640485388) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102815008776339) (lf 94567060373548) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 8412553052910864777244) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 1103489669972656136) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 909828289865531414) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454621) (lf 1008911878707740736) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 981879282807259180) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1103496269726875696) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7969930276531855818784) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 7010510435711887654948) (lf 548869)) (node (lf 8265006124671624773776) (lf 105560230330379) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042021443) (lf 8265123224305089069100) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678058756990325784612) (lf 1103512762401538096) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 42334217805837) (lf 3539297) (lf 909828291610361904) (lf 42334217805837)) (node (lf 58827831894059) (lf 1035953267681312868) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043708269824413548682) (lf 1117019159478976564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960495) (lf 8560027915313891016712) (lf 7449960495) (lf 7449960495))) (node (node (lf 1204243) (lf 102258473893899) (lf 1204243) (lf 1204243)) (node (lf 3288719405) (lf 1026926274868150296) (lf 3288719405) (lf 3288719405)) (node (lf 15101206673) (lf 126450683002964) (lf 15101206673) (lf 15101206673)) (node (lf 136905775456441) (lf 828750301761896460) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618172539944263818) (lf 1026915279751708683) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 918820091528314908) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1103509461182251016) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 1071957876451164182) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3162443) (lf 936849888569327652) (lf 1204363)) (node (lf 12013854883) (lf 119855827861588) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1008908577555300404) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 1103509466014089296) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7527046286980775231620) (lf 3539307) (lf 999903583229689918) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 85765396856856) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323595) (lf 981886980462428218) (lf 130306155323595) (lf 130306155323595)) (node (lf 958563) (lf 7305703361494888349704) (lf 958563) (lf 958563))) (node (node (lf 5704491033) (lf 123154631229464) (lf 5704491033) (lf 5704491033)) (node (lf 105564995960976) (lf 126450682986520) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 1117019159478976596) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007277) (lf 936849886958714892) (lf 2007277) (lf 2007277))) (node (node (lf 990879889489084556) (lf 5771788299) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 981870487788011548) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 1103500666297057306) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 7969714100451206758426) (lf 3244315) (lf 3244315)))) (node (node (node (lf 565253) (lf 3424597) (lf 8560081975002093977638) (lf 565253)) (node (lf 125905692565667) (lf 136348770959444) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143175) (lf 981896874993221684) (lf 15638143175) (lf 15638143175)) (node (lf 9076843046387410583718) (lf 6051207670890045292552) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302667) (lf 3424633) (lf 972891881070067792) (lf 1302667)) (node (lf 130304007577765) (lf 94563771711512) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1035933474257272896) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 7453367386077380771848) (lf 2007251) (lf 2007251))) (node (node (lf 10604437638) (lf 85770967089180) (lf 10604437638) (lf 10604437638)) (node (lf 1396149972701069334) (lf 123152416636952) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 66526426865689) (lf 1008926170412744794) (lf 66526426865689) (lf 66526426865689)) (node (lf 140753999085790) (lf 6493992586751244533782) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 10805829787) (lf 9329000500) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171377) (lf 1026915279751774252) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025179345) (lf 1103475378334548006) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522857) (lf 8781415875692177211418) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1630343) (lf 3440987) (lf 7969930279830390702118) (lf 1630343)) (node (lf 1035923583015338118) (lf 1035947767908483083) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874094915720) (lf 126450683002932) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712016103) (lf 828750301493461000) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473609) (lf 85771235328007) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 136347495333912) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1026932871938080844) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7453160222693544607756) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 1116978477548142599) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124557991190806554) (lf 918820090991247388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350171) (lf 134703731400778) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 7010555464011580047382) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 1035930178205564986) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 8043699245025388494892) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1103489672254357546) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 7305703374689027883040) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 8191102056431446442020) (lf 286739)) (node (lf 2617548835) (lf 112159246417996) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 9150566939844758159404) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108474179749) (lf 134704671424600) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017453136398098442) (lf 3457381) (lf 1044936280431722544) (lf 81000834017453136398098442)) (node (lf 90068884532267570048622602) (lf 1117018059967332363) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981897982089117834) (lf 8043699252721969889338) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 7305658325498614562824) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 112159246352408) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 112155823800344) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 1026940568519524436) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360920) (lf 6494001588452941152268) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143888236557) (lf 1116987274916986924) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592303) (lf 85767679016988) (lf 4362592303) (lf 4362592303)) (node (lf 53332690001999) (lf 1103478675124649996) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 8560172038198548529174) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3375437) (lf 7969930278730879074340) (lf 1597587)) (node (lf 8338730055520019054755) (lf 123154362794068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504384708614) (lf 1116994970222805044) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108203214755541699262988326) (lf 5903588682303826657288) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385041) (lf 3441009) (lf 936856486981271620) (lf 385041)) (node (lf 1351106279510458404) (lf 85767678558232) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871693) (lf 9150611983537613340730) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 882806691161735176) (lf 974947) (lf 974947))) (node (node (lf 5704687645) (lf 126450682494987) (lf 5704687645) (lf 5704687645)) (node (lf 3959857203) (lf 123151745466392) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 1117012562409111638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941693) (lf 8781559983183671934988) (lf 1941693) (lf 1941693))) (node (node (lf 990895282853224588) (lf 119856096297012) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1441187619047604256) (lf 1026906484061798428) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690018337) (lf 134702523744288) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391773) (lf 828753601236353050) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 891813892429758502) (lf 13221568645)) (node (lf 1026915284114751620) (lf 125353654517846) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077637) (lf 112157300195380) (lf 15638077637) (lf 15638077637)) (node (lf 7047274597) (lf 7010438362724686807048) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433735) (lf 3539321) (lf 1044953873154637912) (lf 1433735)) (node (lf 6936768500368374268044) (lf 94565113888792) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 1026926274868330560) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7674755336560062316552) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 864776899422322716) (lf 5972893719) (lf 5972893719)) (node (lf 1396180759831953430) (lf 1117018059967332376) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 12691900407449987498008) (lf 9150612001129799385178) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 135255903944894) (lf 6494001593950499291158) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10671579287) (lf 136348770959412) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695665) (lf 837764094328520748) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709890961569) (lf 101166210834470) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260715) (lf 936849887898239002) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79174032212100) (lf 3162463) (lf 8560289140584953397286) (lf 79174032212100)) (node (lf 3288653833) (lf 1117012563684425818) (lf 3288653833) (lf 3288653833)) (node (lf 50033081294923) (lf 1026940568519524404) (lf 50033081294923) (lf 50033081294923)) (node (lf 58830516477995) (lf 7969714090555602108424) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5436219409) (lf 85770966892568) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 102260353220632) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1035940071327055948) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 6125012663782550487052) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 94567060111404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 1008892084880834588) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 1103472077786349576) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 7674638250666331865110) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972919820304) (lf 1116994971498381370) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 94563772039212) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 101166881873968) (lf 7181459523) (lf 7181459523)) (node (lf 3424567) (lf 891813892027105312) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 828759099465662500) (lf 1138821)) (node (lf 6644097059) (lf 1026932874555457612) (lf 6644097059) (lf 6644097059)) (node (lf 13758931139) (lf 9150593961442522431532) (lf 13758931139) (lf 13758931139)) (node (lf 9003056068993060733092) (lf 127555697860712) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 95118293049477) (lf 3408231) (lf 8781541988576371720240) (lf 95118293049477)) (node (lf 102816082649251) (lf 1117019159478976519) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 1008908577555513402) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449747505) (lf 8560036922513145774088) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013756563) (lf 5637341195) (lf 12013756563) (lf 12013756563)) (node (lf 4362477585) (lf 1026932871938015256) (lf 4362477585) (lf 4362477585)) (node (lf 14698569923) (lf 1026943867054456916) (lf 14698569923) (lf 14698569923)) (node (lf 1007723) (lf 7453232280287582666764) (lf 1007723) (lf 1007723))) (node (node (lf 88521223397517) (lf 105557411659787) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405487) (lf 1035913683047972892) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393756454942) (lf 1103473178237517846) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162391) (lf 8560226081394077073430) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3539277) (lf 828755801064947750) (lf 872488965)) (node (lf 55528894275619) (lf 125351037141003) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 981890277923356724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 6493884492663606050824) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385055) (lf 3359091) (lf 936857586492899398) (lf 385055)) (node (lf 1351106279510409228) (lf 1035913683047514136) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793800333) (lf 8043699256020504772672) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007699) (lf 972878683709308936) (lf 1007699) (lf 1007699))) (node (node (lf 10182981059645284696068) (lf 7113736203) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 12550824099) (lf 136347495612440) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 1117015860944044118) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249001663) (lf 6493974572352735019030) (lf 17249001663) (lf 17249001663))) (node (node (lf 4228128799) (lf 125351036878859) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421873) (lf 1116978477548781596) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738332016672) (lf 1103489671851704356) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522845) (lf 7969741122048971030554) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3539287) (lf 999900283486847014) (lf 1105927)) (node (lf 1368103) (lf 9329000534) (lf 1368103) (lf 1368103)) (node (lf 15637979273) (lf 123151745450036) (lf 15637979273) (lf 15637979273)) (node (lf 860263) (lf 8559964864919107715080) (lf 860263) (lf 860263))) (node (node (lf 1695919) (lf 3391869) (lf 8560226103384309628990) (lf 1695919)) (node (lf 8707709974640019669132) (lf 112155286732824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 9150566950839874437184) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 8560289124092278980616) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214797321) (lf 85767544340491) (lf 2214797321) (lf 2214797321)) (node (lf 2031801) (lf 774704901304713244) (lf 2031801) (lf 2031801)) (node (lf 1794139) (lf 8486529217773582450784) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 7674593214670058078230) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579351) (lf 102263641767994) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545760) (lf 864785692092792876) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005191888) (lf 1103492970520854566) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440941) (lf 7969732118148251156512) (lf 3440941) (lf 3440941)))) (node (node (node (lf 352267) (lf 3318163) (lf 909828291207708714) (lf 352267)) (node (lf 7046832165) (lf 1035951066443415563) (lf 7046832165) (lf 7046832165)) (node (lf 58829979639883) (lf 1026943867054456884) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355992207350703931434) (lf 6272631650169745866760) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14026940557) (lf 94560952975371) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 1035930175722176536) (lf 16040468655) (lf 16040468655)) (node (lf 6510223377) (lf 9150593979034708475980) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 7305604284502109274124) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 837764098019508268) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 1116978477548339228) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999919527894007962) (lf 1103478674856214536) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 855785094336987158) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454623) (lf 105558753935371) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 1035922479140995116) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1103489672657010736) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 999900283084193824) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 7969786163542802956324) (lf 1138823)) (node (lf 11476967587) (lf 1117004865827602443) (lf 11476967587) (lf 11476967587)) (node (lf 13758931077) (lf 918836583665713204) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616135) (lf 1103509465343000646) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 6346382602072256233604) (lf 3391851) (lf 891817192172601406) (lf 6346382602072256233604)) (node (lf 837764100167843978) (lf 136348502524010) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495237412451287052) (lf 1116994970223018042) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657385142991847472) (lf 7010528434717234380808) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3557007379) (lf 119852807421963) (lf 3557007379) (lf 3557007379)) (node (lf 864788446912544912) (lf 5772050456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973385285) (lf 1035953265466703956) (lf 5973385285) (lf 5973385285)) (node (lf 2105589) (lf 828759097855049740) (lf 2105589) (lf 2105589))) (node (node (lf 121506572230797) (lf 9060384820) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 1026906483659030556) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195679) (lf 765696606900404250) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326231) (lf 6125039693076896153626) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106501) (lf 3260753) (lf 7305703377987562766374) (lf 106501)) (node (lf 6778429477) (lf 9329000532) (lf 6778429477) (lf 6778429477)) (node (lf 13356277897) (lf 105560230330420) (lf 13356277897) (lf 13356277897)) (node (lf 131407143297191) (lf 7453115184498247565320) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 3506547) (lf 1071965575314260038) (lf 1187975)) (node (lf 95119232770189) (lf 837764092583575576) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 105558888316992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 7305766411889671651336) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 136347495104523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228276247) (lf 119853881704472) (lf 4228276247) (lf 4228276247)) (node (lf 53332287348761) (lf 126450951569494) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577847519) (lf 7969714098252183502870) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375596059) (lf 126453166161972) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744825) (lf 94563637559340) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401054597152) (lf 1103503965503078436) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277089) (lf 7305676349792728727578) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3277145) (lf 7674728331454972461094) (lf 581639)) (node (lf 95668720124038) (lf 1008926169741606923) (lf 95668720124038) (lf 95668720124038)) (node (lf 15638143113) (lf 136347495596084) (lf 15638143113) (lf 15638143113)) (node (lf 8121032805) (lf 7305604282303086018568) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214731789) (lf 3506557) (lf 8191291228506517274698) (lf 2214731789)) (node (lf 3288719399) (lf 123151745187864) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 9150611986836148224064) (lf 14027448519) (lf 14027448519)) (node (lf 958549) (lf 6272568601973985820684) (lf 958549) (lf 958549))) (node (node (lf 10330573015638421454856) (lf 1035913685262712860) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11585104751532957909034) (lf 8412490002516081475612) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 9150621011627589025888) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195139) (lf 6494019608349008805910) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732825) (lf 1026922976333217803) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 864785693569187884) (lf 1597507) (lf 1597507)) (node (lf 9445746397715736690848) (lf 1103509463195516966) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375413) (lf 7674593220167616217120) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1400971) (lf 3440993) (lf 8781541985277836836906) (lf 1400971)) (node (lf 1333122666856742920) (lf 1117015860944044039) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 99740291233317385788735498) (lf 1035953265466703924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307430383788) (lf 7305649318299359805448) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11879587985) (lf 3489857547) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 105558753935384) (lf 12819226791) (lf 12819226791)) (node (lf 15101206735) (lf 1117004865827848268) (lf 15101206735) (lf 15101206735)) (node (lf 1693419988264583272) (lf 8781343810401557757964) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120409073901723) (lf 94563637493771) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 9150422815860589019164) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 891787500862357512) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 936849887629803542) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454609) (lf 1026926277217255488) (lf 123708011454609) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 1008900880974135340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 55531981545509) (lf 936845487771353136) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522875) (lf 8191327234213792120864) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p40258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a2934c21d0602470a933c1c901b149960188424a4c70874128510380fe440a930c55b22091e26275864a81771e2405d406f80960184037525f809a449a92ec5112215496e2869104a4b3040c92bc4e101b147468e8808ca4ab018c0a180192349494e17b83268f2722a43c95251875207aa927c81d0edd1d9e02c80790ece48f2926c811101e0eca414c8d31051492e03f82f101b1122e040848aa49303fc10151c78176471c09f448f8102123a923c06505e60362922c0c501ae0c8a921c6f3220909960328264a48300dc046523f818a0c9a91ec4c900b20f9c216523b80b210b291cd1d101111e2e3c580baa46f01640a8813ea46b0304919c0d3064548c63b9883c8f071e0c05d48b991b222e4360522f80b200f403651b5817646d40f851bb8f361e9a43bc013017646ec3af47d190ee1f428dfc07f237d05260318148a45b049c0928c20902f230440b522b843e0b520a2c063028948a60e48142904b200c41252278df60d5a8e8d1d10175489602882bf2447087c12547858f0a02ea8dec35d017646f40b4511d817613e488e8782a44300e402c80e5031a01b43c78132a43f48141d9521d80b20374044806d24371dcc3be52198a2216242af521381a6484a145c0770515485e18783b28fef23643fb521591521f3a909c0c1064d484607a91faa41f1c341ac520d81fe0c9a905c84110061e02904c0f5058a0c7a903c0ff05e60c9a8edc07b01ea0b148ed5205908a2022901d1fd24032b9462e91ff824e2dd28fed1fd024a04ac5cc51fd965204bc55c51fb858a0c8a12fc2f304bd47e637f91f78e3a231446c88d6a3eb1f943e2c8b30f8947ce8ae85b8a3e30b140d7486591b22192463c3190755211646488c68feb2364422476d87561db43fa51ef83fa0f628f6c32f06791e3e3c788d30ee147ae36d832f06c21fd447188c30dfd47a62879104a3cf138c06c51cf81e2473a8f0c6e123c1050603181d50281478619791e08f970a3405d91bb0f951f2646887c8a3cb07540a351e38f7a1dce4608772828f018c0a351e1867a44ec1b051df91c61fd28c7c6e1067a463c37f477b91a61dea882c6c10e3a441445b51dd8c0a46be36091af1111476e028809ea3b3234c3e551d783fa0f728eac1b3031e474e05d808b23a31e0c4688778a39f01ec025809e8ecf209405d87670f151e1e3c380baa39b02ec21687871043230441051cb8102472626e80d88f3723043cd51c78f3623043c3479791a21e5a8d6c0bb235a1dba8e2c2ff2387019412f51c191521ea23d2c8d30f4946fe10f82a0903b234440e51bd8f4a46ee4698784a3731ee40f651b781d607ac05d91b5a35a1ee20c3c07d030d01be078806ea3671eec8d8c8d30f1d46be47188b684ab01fc12a5139810244e244fc8d9113d095617d829c849b093400d8254831301f40888188a35b23443c151ab80ca0bfc8d4c21d04bd22c634e87698ed222c28d3c01d0062092a46ac8d50e39469607c806ea34713c425d47f380fa06223b5c76b0fe544ee89d87f4a343089c11486d6a33f04e412e8f58a33b07842dc519b812613128bdd17b0fe9463e46287e191b21f82402c71d0b76463c46b476d8eda20128ccc21f00a2093a8cbc1e7075946561d6834b232720143f5c8e30fd5464618c9116a31f236443e518d83c60eb289dc8e30fbd1f8e38e913b0fc51c0636d8700a31715ec39951898a1a45a28c3c13906954616196825d069122ee45d86c0908f2324423486390c6238c3d651838dea1d228c0c86b110a1ff2421c84322ff238c431517d90c645ee47188c2a2f307f42f051778d82219c46488baa2eb210c427c8e3109d45ce1b98375066e0a6a8b8c8c90fc545be016802f0bf545b62c1809303f606aa8b5c22d05fa0a6a8b4c6f30a7e04e4298510f8d8a443a8b3c3830e65459617c829aa2c7143c28a840f0026204c468875ca2c31bf48afc5b522bb231c464887ea2b71d4438851598442087c1bb515786e60ddc03f821f05f60a6a8aac4eb2259454e1cd8372a2a3018407d806e8bab0fd42ea514f810213941fa848e8e2b1d5c38a514d86fa0dda8a5c0c1018a16a2400c8d1100145263aa914787021cca8a2c0c501aa080a000c007000a00042658529085604fc8a1c8230f3b22a43ce414983ae05228a0c0cb01a200ca89fc6dd0c1644f638e888d2277232446d42238442088c36b513989ce123a89bc0670e1e1bdc21b513581f20724100513389de0362898c57f098144be270912d839a16a2895c7590e2944a607c81c90405449e07c912580c201ba437c8d110dd448e2bf84c4841702fc0668206840b082c0608204a2431b8c37a8712a23f13e440e911d91a220e22eac08109ca121a2e8c5d50ba21cca88dc1cd0402080c3ad85c50e65446604083ef0946137424351178e3a0eac46b88d9100d445637685490e01444e2c19111870a1cca887c383221b160c399510b8e3211cc884c55d220f1c74431910591c62352881c2fd053944061128298a1ff1c642398674a1fb1b6c37f860521f72314445c8d9111543e615790f78e3a1f6445988dca1eb1b1c33e90f38afe1cca878c71908e6158a877c4ff0a0e0362876c6db0dd6150438050eb82320612874c6db0dda1c02873c71b06660e241af4267844a0be413350e58e321624288855ca1c70c5415750e184ba09f237ec6db0df9) (ReplayFast.packedGroup 6 0x43944f28a6726521ccc2be9326a65301d4039837f264f2584992c1e303291fe652986f5153614f437386cf00ea1fe45339323a4324c8443347f98ff227941bd915302f6258451d812f13791fe603a807706660d943fc9321908a1c0298fc5e70ced4c762748690a637143c2b1531980f213543c1531780f603cc06c53158032092a989c07b03554c46397873109754c3e2bd8574916f18b444d88b6a55b07ac9568088a61b014c050530b892a48f445993098ef6207a92bc1cd0202495a983c19301114c163728250a60716040d75301807a10b4797d24f00d93cb6797862b1e594bfe02580a0a5fb0bdc2718690a5f704440d352f9839e04440c150eb8cfa130a2efc56b21d517662ef87230bb14bde17a8322a5eb022495681eca5e744ac38a8206a5e3038c021849901194bbe0c18187023215ba976c103064518f62ab85a88c7718ec31e86d6a5d717ec36b52e981a6050a973c06f03494b9617a832487f3154c1ac43f787f20fdc36b51bd80ee0b9c8de5271a4e24282971c2f507764b5a2e8c1a30ba24b861e883cb0e6517460d085d1064e0ca406b809d0a1149061649240a5bf160c0d452dd8096476c16280a30b0606a41c18328a5b7143c2ae52d9a43a1e9a96bc103064d4b561e08ff0a5a713343c152d18b9a0822967c3c70e654b3601b849900da4b2e90d808aa59300dc03652c78ed60d2a8c9d19307554b1600c9124a5870bdc18f52c185ee0c8a933c06324cd4afe0698200a57b0f0417a920ca5770ba43c352b9807601b295bc1d907494ad617a81d924b14ace0ec9132a56316cc27c52af87c210aa940c1d500c64a02956c77b0f754aae2758436a2670c0c89952a98f221df2953d1e303d94a96197835ea547126404552a1818603041d2529f867a1f8440383aaa53b16cc0f642cd827e1e743b142cb859a0b2c39943bf877e1cca94dc33306c24a668ef88d4a52f22a40995295902a124420851b98f0646e2949c51f026945668ac824aa5134a241d252918f261d8a1f6c3ed086d4a3e1ad8168a51b1d943ef528b809a4492944c3030e8d4a1e1f0842ca50b137c21b5241896a028a91dc80f0e390b4e27680d8859f0b4c39782cea21f107433c910f0c25234601b88d0a46f07ac910c7bd243b1dcc03646c190aa1b028f5c0f70966028a1f9c71d101e0eb21f8c3f307e21b5a8f0c051059a12e405151d5837e1e0a8e8c7512241458e46d9137910616d2471c83511b5238603991d091bf1bb48f548dd81be475246cc51322c51d9e268876691af03a427c48d382164882468c073243923263719136918306d491b48bb899648ea459c073248122a638d91e080db016403646758e2e19d233bc7170ced19ce38b86728ce31c5c33845618e3215822aec7190ab9181e36e86068c131b74304416980ea05a2046c07301190a3603b828c82d701d40b5416f80ea05ba217c05f085d10b602f842c811301cc044447d80f211f2215c05f085510c602f843082db01d40b6413f80b604fa23dc07908f5022e039808a811f01cc04748a389ea126a19ec6e1067911fe03c847e8dff1b6c37f435f8e360d7a2b1c7190ac5157e38c855e86cf1c6c1b343658e360d921b1c71b06c50d8638d83608e071b6c38145218dbe1482147c077051d182e36e860a8c071b7430146058dba181244cc8c911752236464889890a7232442947ef91921fba3d0c8c90f412216464888c90bb236446b483191b220c23eac8d90fa91ebe46c87ae8ec323043b04827918221723c8c8c10f211e0e46887828ebb23443ae481191a2209a407c811101d1ffe40887fe8fd320443f447dd90221f723e3c8110f8d1ede40887b691072214441486b910a21aa42ac88510a9212e442884a906b221441a47b5910a1ed244ec8b31145226e459889a906722cc419488f9166223a3b2c8e30ec92256471889c90f3238c44a4803900621e2430c80310c1210640188409037200c40d4875915221d242fc8a910bd1efe45487be8ebf234c3af481591a6205238ec8e10e39236e46f871c91af235c38e48bf91ba1c7245ec8db0e391b0645f86c0916f22f43604765916e1b02009c76500251d8e3b180128ec31d84009475f8ebe004a3aec75d002549ee0d9927a84bf019412f51ed8dc247b290cc719243145ae03f916aa2cb01fc8b2515b8dc6456a38ac6e30e2944ae371912a890f020424340a780f6029a051c07b01451856372861489130204244448d81021232131c06504c509860328260854301fc150429980fe0a6214dc07f05350a7603f829ca20301fc880429f80fe0a7a387c6e30e1d028603d80a0813f01ec04f40a580f602920a1c0630285184e37286128c371b9430d46178dca185a30cc6e50c311c4637187108e271b8c38950eb80fa43aa0c2c07d0309060e03e818284cf019413352838ea61cca940c30323cd49fe33c8732a34b018c02591a4a4fb05740f6527b80ea042c0c68168a4f31f943ecc8b30fb149de25a85d0a4eb47f461652298392051a0d3c063245106960d38731034949ce33e82d09edb41041a18f6ca42b19f425d512f8b9a44ba148c07505211ea60e685cb040510de0338436852305bc14892150f510f6e843826f1d650f4e1ed872507a549c682883431ef920b6401882ca2a301348a8526f8ef21e8e46887a2a4db0b5c07a8326a4d700bc21251a980ca)) (q (ReplayFast.packedGroup 6 0x25628c3c6f3230d500623986769f5701ec03e81a49f5301ec03f807d1dda3ea41538faaa7ff0e0c03d807f00fa0b3c16b83cd0e5a06aa9fec0c7004e050a7e5c1671f954fee45f87690d354fe638d807f00fa0d946cf9298a7ef4c1416b53f5850a0d94339889d0ff522c645888bea7e7032405e8326a7e3005c0148250a6c719949b153ef92c219ca9f2d3e50dfd4fb645f87690d414fae38d885ca7a71c6c9e953e78dda4f9a9ecc7e927b14fa603d807d1f46064c77953e786961c049f2c76b119d486e01b806d243622ca9f1c3050d414f8606480bd06454f7e3b488bea6a74d4c29053dd8e620f729edc6db0dfa2314445885d0d6a18129ecc8cf0dfd3c260c88f08a7af014c05153d58d5e1aec29753d3850a23548ef835e845b08ac11686d6a7a31c9438f83370dae08b41bb53cf843a09829e6c0c10a114f2e0818508a7930174107875ca78f01e42698782a78b09ec82c53c385d607143c353c181ea0aec05153bf83a20db40c153bd81fe4eee0e580d8a77303fc9dbc1cd01b14ed61788322a767087c14c53b183960bd41e083a4a75f143c2af53ada1f61bfa9d5c5e70c114ea69c880d900fa0dda9d3d1f721d14e9618a9116a7474cb433953a18d3a4e7e3b488ca9e5f3cbc215434f86a21c4a1a3c3470d660d3a9cec037092a022a9cdc55908f54e668e0877f01154e5e0dd810f02d14e56287910aa727220c46d5293808e4a4a9c8c07f05f603629c7c51f0a951e3e28f806d0f1e04d225ac4b50a114e362e281a3040d4e2e08b87f2a38f016c8e351bb837605a48dd813ea71301549c3c60f04a14e163a98746a7070b7410882a505194e0626c861f08594dfe0e7937d8222050a9bdc1d106da0bec1d2537985920ca607a80a286430ca40618320a6ef0b4416a937583460b2a9b9c583013a06ba9b8c6610cba320a9b6d36d07b94dbe32b869ca6db4ad42f0536b83b616e29b4c5e50c094d9e43c8888a3bb17948ee53658eb21cca9b1c41d0c254d8636f88bea6bf2214450535d8dc222fa9adc8bf0ed21a929acc0f701454d5e38786cb0c294d5619687e906794d4e42588daa6a320cc24f534f8fea222c30186bb0a414d362bd809d269705ec0d6534791aa225433a53458eb6175a9a1c8bf113a19da99fc1fd07ad4cf62be8da6a66321f42da4da782f615c254dc5f700652a4e42588cd0e0129de20e84c494cf205441d4a53918a1c0251dc1e70b7d27962fb85f500651ece2a18521080206bc26281db09e216fa355ca930d561c5c3a88a9b0db61d4c53b807900ee235442e8895118a19dc357870114a614dc51d46ab95261ecc434889d0d5629dc6d38a670af2167403c80770cea1a044f2874726531b342b74da78e324d143d94d6780e601dc18882b294330df43994a05a40a0eb2497c1fb03ea03623fcc31505651ece3558a770f6601e403b87f914ce16744f2856f0d9a294c3a5874706061a0454986910cea138c45085d7108a154c54d90ed125d279651d86ab14ee167403c80771526279434084e90cea1a444508303108a1d2c37386f514a62a6c29c870093cb1c5c36f87470dce1bd45298a9b137b14e49904961913a22fa3fcc07500f24cfa3d9c07500f215e499f8a668db30e1c1d646aba66216ac03a8a190d56299c3fc8a051ace27943d987330db21b8c51d8a9b0a8626f4993896102f615546d349bd8f621edc42289898e3a1ab438047b380e601dc994837d0f6626244de87d904720ad26b3d33d0e3601d403b8d668ff301d403b87f913ca1c6c4de86e11511359e4de8a8991aa0cbc8ef83648ff34cc450c86ab14ce1fe403c837b07361ccc3a586d90dc61b243728a3b1536454c5448a530a8615b4375865b1ace4d068fb86fc8d57286499886ab12c21c6403a807926821ccc36c88d5147645fc98d53418e3201d403c9341268a158a9a0c07500ee1aa435f88d50e3a477c3db8365264e27941bd8a048d571c6450c933100ea01e4355933fa63628ea355c07500ee21b48bf87ff11aa1aac36c83650e660dfc4f24a1994324d0c4b04a199432281403a8079264e1ecc3d687b7106645fc9a08a670e32158c354871c94331fe403a8079267e27941cd874b0b0e4d1c533857b0ace159450c8da51b464d264719338a68f01d403c87190ac24d16435933d11b54d0e03a80790afa160c51d8a6714324c6c99c883310d14cfe38d87f900ea01e403b933f06c60d941c386ab0e9622fc46a8587106645fc2b08a6726834ce42bd8a18a67f1ffc38e933d8dbe28ea99dc32f06c94cde10f829aa6634cc499b9339143219e4549933515114ce603c807326654cde03c807710662a4c38b86770d4e22fa99ac07900ee4c7a998c07900e6229444e8835266a19e45498a890e2e4cbe36e88bea65b211445047f994a61bd454d853d0db61b9c3fc89e50e364c868fb87008ff3294c37a8a9b0a7a1b9c3fc93210f611fe63fc872f0e5a294c37a8a9b0a7a1b9c367807500f201cc9968a050736454c9978a6702f6258438088c50faa20c499889890cfa4cd650c933389ea1272998c72f00ea01cc03b82b3032a0c140ed83d8a65f14f4991532d94a61bd454d853d0d9e1b3403c90e9118a21948728a67264e25840bd857126571d0c1b9532780ea01cc99247f994a61bd454d853d0d8601d403c807300ee1fe450290e9118a1ebc3fb886521ce) (q (ReplayFast.packedGroup 6 0x6ec0de9194a4df038c0df81910ab24a8c9379420a85f15f40d7542d8992124c23d840f2857205c41554299fda09bc7f1542781aa031410454258956508e1f78486a843042c0c8816aa83f15ac3f9541da342470a886c37f221950661de83c906e1505e1fe86d6a82315b42ea53f9822a050a9b1c1ff0a0a1772985c38526054b5627483fd09114a164978f0aa4e322fc44e8670a4d7227443451ef82c20d828a3d0c5228e2ad40958b94a28f04940978b24a18b2b84840cb71024e316282fc8ef122a04bc47e486390c6251c095895490c7049c092899e832b218c0ca504986f61cca820c6f90e8d409637486fca0271d6c8a34f7d88ce4a142354f1b8bce180a785c5810bb93796397872123dd295e0e5939094ab1b744f0913f10ba0aac45686a4949f1cbc39681a8942f17cca0e49e7906a22424f0c8bf10661282471c8e3114524c634185e90ce124ae1c2867d013a0b52493c419084200ca48cc01924d51f1602980a68d3f08c41edc6e126ed01ae04093fd12b202f400b87c5224a24c4064802923860f6c34f875913c2084c15180cb00f600ac21b8a5502723b8c7268f851ef601ac9858f7f0dea116438947c592b21a7c3e289190cd223e23e2c9590426278434f80c90052470c9fe87c512331bd434f47c581960324348825d0eb2020403f88f90e26114c22c855308be1f1433e892b12320f6c81b8f5120b619b452b49199226249c48c84f50812417a3e2c25d0702020403d807f05aa0b5c25f8305046224ac9b487c5112524ae040807b1256285c5278f1b07b51f163e3827c8d3f2784064869f04260e044ac80cb00f601fc4f3866b0cf61a4416a82d7060a08c43e24a95a06e4144336905a8f8b032401491c30f8a2a74551825d137f1a0c82d47c58dda1bfc46288cb0fc21f148f690e1137d279e4f0895901960324040807f13ce41ec8628691152a19b486a49e793c2256406480292386279a6d0c885115d279e12e905893c3256432689e113ce23e433089eb8cae2a724f3c66113c2195c37a8a9c93c31be433089590c9a23e434f871b04260e0403d807f06661974548867b05ae273c11886e10521264e37b88f98eb21c421edcf7d20a23acc93883db02a24b5234fc21307022564040807b00fe264c47c82cf05ae0c1433e867b13aa27ac4f0865d0bce08fc30290251e16404c44584950cda22b434f48f993d61c5c47c901913dd23e64ac88f913c21d6433489778dea1c4247cc017005217f41284291917a45c419e421391f2279c4f789590dda4ff44bb838714661bb436d807f00fa231446187eb10ba1c6435c87171bca36746d0834905ca084c0dd810f052125de47c895912ee4ff406480bd00520c448e183231eca40ec1a19080a06b161c2dd4a3fa0f63cac153908e93cf23e44ac8759147e1bd4388866713ce25dc06580c9017a020403f832306220974820903513d61a443369048a0e716249fc50018eb2448247cd36311f225643ad855322413c6e09c8ee491f34d8c4dc88f912b2263c4b68f1b0afe41cc8008a6ea0e7263c4dc896d0666059c8398aa29e3728840438f1b050a2a8a78dc07b00fe3c6a9b1c8f92822263c199871b148e1b7ca0b9419117e2274551828527a60e1c3aa941b153a1be43a486810ce6178c2f38a910cf24d8aa0ec6650c25506e37885e922095066040807d0a16143c9878a6ea82f032c05e850912b223e4a08898f150a288403f84f515460a1483c541584ba22da7c6c5e50dba4412774c08100fa15f42b94ee59f1a3ba42498ee49f1b125424b8f8ca82323cc4ac87590196031c37a8711282216a43a380cb0192199c3485411870601ec03e857d03594fe609c8f82947f0324509c029238526ce27a916292974e4c2dc48f991f226cc4ac8a13129628fc142833300f601fc9fc81911e3528fe51f871b0dda1b6c42e88c50e02151c49c50778a021782530c5870d021d32509c9b9010201fca0885830afa284c5308a7d050a11cc83b541390961482a08c383281f01ec03e81aca81b090c8f649b38b561c6c4d985430db61c6c9d3540b8b061302a04c5432641501e2d4874c9303150c9d349738af2400247cc97311f204ac4c0540580f601fc16a82cf0cf64fc2a01c65b0dda43f29ffc88f0fc926e61c1807b00fa26e283ac239065a41d419e4ef59ebe0d0c81a4ed99db23bbc1a18ef4a6ef1f8c8f65115918a1f848f64a578272295a4a5c94b0dda08e48f690758fd2233c5195073850a4fe24acc95906ad40663768e7ca02b211451950078bce1812800c08100fa16742b94e7d8db647dc519c6610dfd26e62c081fd035526ce36d8919146647dc88a4959a7fa032405e808100f6005c03f80290dc61d6489291c311e60e0c7d583cd077a07f44ac89932002092c4b98e7d047626e44e3828513661ccc2c1857d133a26bc2398f1d055641ca4d9c9b3019602f403f8679133a142427a831120e939f603f8e7ca0030f341c1807f20024dda4acc3831f560f344ac5001802e00a49ff867b04a13ea623986709cfb3ea4800835d200e39f41379018a00340547a28343200128ae32e860492b301ec03f807d035a1cb42be82d512b228ac095892092b30cb44ac833d280604ac11c88f8a80708e44c049598dc21fa438c871c920311cc2ae48f391e62564480812f123125660938125134523ce479894b0256) (ReplayFast.packedGroup 6 0x3a447ba83cd02ae3d02748ce9100ca01840a68e969d23005403080231d2250e4128814d1d0e052c1348e73079a3ab2748c139231128e651c8a510a1a04e47484a878cf61cca4fecec30eb2512c4fe86690cce2a1c740944e950f3b0c54389fd00ca0054011900104a2516ca2a94532019516e135826f28b60f3480f54458cce3a02761c35123a12a1e4fe80cf017e0194030801500463a4c8e886f50ea21c3c7618669150d3b0e03280611d26018c7298015004619a41288e8304d23aa41dd83431d8551062868520950f0944741826928b929c6333846893fb27f42db84f100ce018454386f708d21c1c53890011d012a1e3ac870f288a29c24fec5b709e2019c0308015004627f42348669150d4a7e196929ea867201c980c31907654b5e2948f42949b0f849804a35932a08fc4ff49fd8b6e13c406780bf00ce018400a802308d219a4128832706a251024aad00904ea40fa2dbc5b70dea25543a8870f25ae50cc4fe86f50ea21c3c33480150046094406780bf00ca0c9c4fa899f146a0c6411f900293fb1bd43a8870f286619a406780bf064e293418c89fd0a6e27e2526c01500460944033806500c640fc7a790030a52269411f8a4ca8d74a3419e54338cd200540118a8784a2033c05f806700c60c9c543826b04de406c7a3852928652a1e05f80cf064e018400a802304a22a1c73c866704ba0c645014a878cce518c11f825d150d518e12e89baa5af1bd42db87510e1e255406780bf00c200540118669064e0944a3192d728d309a41358ea8a8cf4da4a32d3ff067944de89b88b4a8c70054011825128c302fc067832700ca0184a28ce9328a2403296bc0611d0640bc13792d6a1333b44833826f21314b5e067801500464b5c3348251203d517e3a28648a8bb0c9c754545b80c601847ebcf4b1d0605447eb5459829e391aa2bc14f1c955156032806300c23a4c9b9cf5902a23f824aac6f526e616dc032806300c2005401187590e1e25545388e931eb219a4128944f201a05447f09453879a514613a9044a89f23f4032801500460944494823f20195126032806300c2053c0ad8e4894e3019c0328063002a008c3348251289229c447e8929047e3d0c294900894e30054011825100ca018c29f89b114e204e411f8f42a8930054011825100ca018c030891b134a293411f8e7502aa3d0a4aac7590b6e1bd43878955288b199ca2291889ffb097451c4955a6e61d642db8061002a008c7fe8ed10dea25543878ea904d23a0c33482509ffb4dcc2db944900c63e543ac801500461bd4137826b0e1e426481783cd04a23ff433181511d0151269b985b7289151361378f70a8931d64a24944b8dea1c3aa24c015004619a4128895504de09ac80f5447902a103aa22ce810a7e097453a543d819a02fc03081e7041239c2a19c66723114dce2db91d0a31309745285001819a02fc031918926e605540ae90011e714dce8c480cd017e018c7c0815120023fd28c4c0cd017e4624800d001041146268c4806300c23adc0a98e4ca31745d48c5806300c24b1e0a58e4ca317018c8ba918980c2399a8bac157029a3ce2728c14b1ca13b5e104838304053aae0308ed704e23aaa86bceb9029a3e0a7adc06500c6018474a814d1eb5428e1348eaca1370e149b950798afa05ec0d4505fa86645a27e7ca4903ce27e2740c25d125916de7e7870d0a6a3a0422685b6a087398c1388e649fb7033c05f83268b7b09cc13d8fda8b6f3a043a886f50dc6034406680bf06a225542de85b707360dec3a583d90b52080c1bd80d1017e15f40bd9049096a06b22dec8f50ea2076c2de900b873625f61bd83d891eb402c51745bd83b61d4447a85b510fa1f844be81e1208604ac2de497d91fa47b448248f5846225f447a88fc92fb076c0f09043025625f2821c9a5133e26444a3813906661bcc286838322d20f6442b8387258d275e431905e92ab1d4437a80d1019a462c1dd85a90e9516f60ed8751122a288c4eb81e10de604e419991ed12aa1f7c1c187eb109e0d2c8b483870a220f648c58a268b6f3fcc2db899f145e25f48f687e7110616f24bec231047208fc4be943b146916de7f985b7201726c409589228b6f16dc43e887f0fc2214c80588fd23122692805c12b23da08c447ac239047e23d4a1d89289fe7275c4c8812b12093b362be87329d2314c48ba85209d03033c05f806500c601847408e911da641a47cb826f21360c9c1dd834321ad3a4637a943900ce019403180611fe63b347288e910c46294409c892c9fe71bd4a1c875101a2033c05f806504f609cc82183270d2250c2740d43500ca01847f99079201609cc740507980ca018413682791d213fce03280611da641a413590309f9f1d4437a86e301a2033c06680bf00ce0194030805722b6114c22c943d215e432485b90531d6a16a4137826b007a42248138323058a0ae485182c71e4e41e4399807305ca15f42b28567040643047e78ff3092e134446e50a380ca414c0318f7f076e0d0c8515443858e4522a20c06500c23a2c81d8275200950fe137826b202d50f60308eb500ca414c06780bf064e09bc844543b8cf6186aa1cc06700ca50de2f98646a86b00540118250a867213c43d518b8eb21b8c06880cf017e0c8c9e583810cfa462aa18d1830dea0eec8ad53f78e564fdaa10c775104610ac003806ca32b)))) (q (q (ReplayFast.packedGroup 6 0x20be41789790dc21c8403c807714024cd433a89310cee1a0435586bb2082260c2c38717117e442c4198a632672167453949838e4241042c387170cf622fc885883313064ce42ce8984942b198c38786430c820bfc21d91a90c2d280638b898b8dc225824bcc7170dc201e403b934700f201cc03b90f705661a5c45f8833093920be370872100f201cc03b898b0cf619e450d89790e2e258433a89310cee1a0435586bd0df21d2441789f3a1ee0aca417c387062a27cc9e9882e9317262c370872100e601dc50a867d130e2a2c38b8a2b05660c5450089610e2e01d403c80770cea24c433b86810d561af446a86f923be1d241b2839b13bd28ae38b90f693174dbc4c5867d1456286a9b7c07700e6090c15a87d722e21f74370833d0d721c724c5c98b14574cd44e9c5e7114222144cdc23f145520be1cd89d285630ac4417899b0cfa507a417d4a3293e26dc03c8073093a20bc44a936ea947527c4db82b10d2e1b7403c8077138a528638b9346a93f0ac433d941f862225c29b7d33513890ac64e294a3114e1f749b782b10d554dbea51889f115a1a0c9b742b1a946228444282b112e219ec33e89b71336179c32e94a10c050ac6a4f89cd00e601dca0f82b1124608ec33189b6a947527c4e6807912624cd435589b70cc619ec491941f12e1528620489a0a93f2714a4f88a1108a28cc37589a6a93f01e40398077266a19dc4db86af0cf628cca4f8970a83f01e40398077283e273415987d70fa6211444a8a330d5e19daa4fc8c50faa0acaa18c39b0e91507e151807300ee0d44a0f88a70fba0acaa0fc7270e4201d403c80770cea24c499a86770d021aac4db85e30cc61bdc82094310e92190c0ec839b073a39ac8e191a11f7600b4a0f549d8ca608ec9b442f385e609923e1c27f26d2222c3e1549b8a3e04daa4cc02d00320942a4bc37306f20df48b55495843a098aa49d32d0e0152463698646a91f1a949cf8702885f0f84217548d89d20bf4348548b8ea61d2a7d3c40927553c2629c850d0a653bee77d8f091f4d36866d0869ca9130464a0f513380c203c489952ff81e24bfa127c21f049d521e36b83f10bf200ca9edc54327b545961f1849308f539ae112916492ab25541378e6aa90b0124300841096e32dc45ab823f16bd2dc611c823b16e1520ea418cc30a72336aa41c5370a7a332a533c4990086038c26583e114ce4abc40f8821102a20f4207854509f1299e24c804301c614ec29f840f14ce13e2a40c075021e06ec43b547f8a7614fc2a08d1ca8fb080c809820094932924517853d144529262a18539149151ee1969104a8f309a472354778b0606baa3ac197014151ce2878520a8e30c640f85393a72616faa37c56d030951b61258618a55b037c956545f8a361b5a77dc193031a3beaa2ec1db110616faa2dc7530bc151560e1852d027d514e0d08732a0ff0bb4172907ea87b064c06f808aa59f00fc0c88134a4df011c93745b7807e037c2db52a985560232904c5f30c2547c62ca88030f3d462e40783aa8b33208c43a8598a2b70f3c96750a3850a439a83cc37f030940063cf88030b313f3e37587009d9f09bc8454ea7a7fe182a735c26b203539a61348ea69c833b3c24b8e40842b085c10a87649cb31bf43b288c29cab17cc30a4e2fa1463a5a4b4c96903c6282246ec07511b919262f286028c8b192436586448b6f064c2db4e2d8cfa02742624a39877a08224fec3e708f526fe46289778fc20cf2426c23f23d918463088e2f03223962308c193031a38b22dbc08b255204d2161c9fd0c220b0c2db870d019e02fc032866712160c9c7408319207516de4fe82c30e1a18441a2c0cd017e082474842c3868a21340a682c2868b0b0c0668611017e2134104806500c6055c7a082731e690b0e0668611017e213410480d1019e01940318061068a395c72a8e490b5209c413688631c96391c2be831f058648240d74345819a184405f884d041227f429a85b709e2019c0328061027227e45248fcf08ca50f47398e631cd6100437a862306860d1451c945f1cd1248e37a915a909b27f430885350b6e13c403380611246119448d8915080214342908849111e2132487c37f20f12136033806109e21194200890b019e02fc032890f083a24a4193865d0632411c756826b0c1518464fe85350b6e13c403380610c2225dc386892311fa0cb4232891b122a10042868521109a1fa44df890f89ea243a4dfc8fd083a24a411f833c92ef1d644df89769eb700f40368411102a1dc24dfc61101a2033c0328667125a3d6c49a8691137d3d6e3088e809d23018c8c546118c223a443338ffd0256518a748c9fd0c221c34748806500c63aae0a68f509d2301940308e8a9ce34c2404546118eb227f42db84f10dc60344066806700ca018c030846512ee1c247388f5b0b521844755827b1d223d72755c06500c605347a78157079a3cd2308c06500c2005403180231d2e39240a588631cc60e0c2be83cd0e663a2413b8e750c220942738c9fd0eb225dc38486e32002514c138826d23e203440668061002a008c0a588631ce23aac73c85a9049609442be94438cf64522738c0d1019a018400a8023079a39c473085a9049615f4a2151f1802a0344066806300c2008c72a8e4b1c8e218c2d483c7079a092c2be91f0a8a7018c0308e911cad4006031827304de) (q (ReplayFast.packedGroup 6 0x11b468d8d47182a336438c831511aa21748bf880726360584af1848b01ae552c8b955e3a9821b8442e880719b20dfc2c195e18766577e0ed81a8aabb15f4a53955d0cf255baaeec719274d53c6a868d24a90f1be4a4354cf83c61b841d994f1299e201aaedc243227d5766433885322d14c76904931caaf7214c43355658ea2559298ec7510dea52f43a383a1263953061bd94c10eaa55eaaebc6eb2a81575666a8c0d1a9a0c54121929eaba743f446286bd12ed57463599464ab9b1c64ae655cf84864d52ae6c8d522fe5682ae5c5110ab95726ab18c0eab8f1c5c45e55c586ee0dcc17d829aab871b6c99055c1a0a609bc75a53418db64d02adfc38706e953c60f194f0ab7b1b4c1b855bba3e61c02adcc23b2a7556de29e8d08ab6b1b849aa4bf78dc2347cabf8bf6a9c7538c14d55b38d9e191aad8c51117dd56be11f8db4ab5b439468553ada75a3c6aab3c3052acd56ae2888d0aab53439462955a7911e5272ad2c6e90dd634faad1c23f253d56866b08d4321ca3552acfcf1b2827504c448559d8a1a34ba8cdc5832335566e36f885caa6f54dc37e5599a27a3c6aa71c5f729c556163f49584ab2f10249a95595a386191aac9c6df220d56462f391aeab1f08fc302558d82c20a041bb558b8a1e4d4aac4c32d1172294aac3c409269d5616359833cab070074892558182c20dd2abfc2432a7552be079809ea9531b0c36286409b4f1cb4a548da709d252baabec281263d55ee1cd8a00aaf305fc1d185710d9a1d2aabbc879118555d60ed86d8aae70cb437887649537186c30a8423153555c60f39392aadf0dfc2bd848102f6529c2b886d10daa455c1b9861905f612ac14d81ab2ad2008c52b556d901e485a9a9c6df26a555ae12189bf937e43a2aadc37f02f6556aab4c0930359559e0ed83b283bf078c0ef8adeaacb1bd43a340a780a2029aab1c2432ac30cb419e54b988121b7c46d88bd297220d4442849f05523e9aa53c57d06fe529aa0bc3fb282d557e1bd9364aabb527c9a5c37f2695556e2b886c70e654d569aa871caab313a406c55578d9a15c2aaac0510141554e29e8b8eaaa3078c1f9554f860a0b42aa6c53719e1552e1c383aaaa9308c419e5547847e4da2aa2c6cf22a5550e26e8488aa831b84990553f87ea1394244553d88c2013c2344a0194021d2a5cec539173954ee38b85e72a7344f430249bf865a26fa938c7170bce49c2a9bc8c510ca4392a9ac589129554ce24784dd098954c60f09392a2bb16e48ae86fca2fb45f42b1552f87024d92a96c6db0dba320a502c389140954ae3a894bca96b1baca5a533190ca4cc299dc161267554a62a18702aa4f143444c55258a060362a8dc0252a35548e37187570e65487e90f8700aa430d646da551f912a22aaa8ec6ed0dfd546e068848eaa330ff424747b38b06231446687f511061ecaa8bc753208154563aa8746aa071c5c2f486e91172540aa89c84b112152b627482fd2a251a9ea5686a70d5219dc9358562a95b23549a1917f2959192e37c864aaa270a84018848ea9271ba4a498930aa2314e469a550f8caa4092a86c41d142d542e0e781110309542611884010c31541e37c91c30c9554164df8702a9830e6ca605503918a1bfaa80c65b23ed53fe35d9342a9f3198c2f994f8a413198c90454fd913e22b434d54fb8bce266aa7cc6f70c8153de2f49342a9eb439468448438a1e4c6c4218520a9e74d3c46254f18766481690286fea9df007412854ed8d861ccaa75c65b21f953a601180cf0541539e18e82d8a9831d54a6053658dc64d9291dd23b075d53968ae8702a2774cec89d91eca9c7087c30c54e18cce190aa6fc0cf0065537628085530bad536e20e8618a9b3107c2624a05940a43a2a6bc42304921862a6ac6db0dbe317aa69c1c701b12ace095812f1565534629b8d42a6871c5c9a154cf8d5a2172a66c31926b5532e1788326a993231437e54c78dba52e2a62c1e7154d530e11282f9054153063a6874b0df25232a5fc0c301820a840168182a97b1bd43a554bb8a7a2c7a103c1c7040d52e638b94b895131c6c54454b98bce4d0a8fbd1f70e0552de38d8717185952d629e9320a937150c2a28ae6a8cf193ca3352f581be4bd28dec1bd23794b7607a92dc91bf1c6c46f542d808e526a9fbc72727ed50860749420a8530f8ca1645bd8b7a50a29e1c05d278549f6072927c8ecf03a43b354978da6525a784c6eb1e1144ce03d9132a59f042c96752a980824aa225ac0f709694a8e07192a2a71b07349c653bd85ea4ef28ddc10f23754c1e01f9306a69b0dfc9a652cd81c64b32469c15711a552ae2be94aa844f089c131516589924592a37c1d328dd50f601f943c9c5b160c71654b38c9e4da2920c0f7248122ce06e88b2a2a70dec8a9548983a65222a25c7512895177e0e985dea3071d448c1510185f24402a4fd49f2962028a6d3c48b091200c41fd8da7053d52c600d801d0536035c24454af8e5a1c843a3874d0d9a0db42b854ad8d76158aa55c17b0ae552a6397872d294f05eca52c5710daa0ddaa51c07500ee4ceaa4fc0c3018a0a6c0188488a83f13bc17e80d8a7c713d42da536f89d21d1a9a3d31b147929ce38c88be94571b8438d88be94031b3c1b849858e9a0f6434093e2905f20bc158493784860ad2417c82f147a04ac49b49838caa1bfa4bcc1fd1e15) (ReplayFast.packedGroup 6 0x28b4b25964d08e6593c2a486e10e3222f48b8835b0ac225fc4bd86ed2ac20114a7f86bb0a2614549a1813504224a42a7fc6e10e3222f48b89561008a0cb446d886b28f617c4b1c456188e6593c3708719117a21148b888d5112a236c4358835065a1bb419e86ff046253fc32684010c2e186c2f186cb28da1c8433881610d0215842c38746ac9f1c64692564d8dc259245fc564b8e321b845f19649917a45c49264a3183ce0eca516c7190dc2062c2fe835b146228b45f98d1b19ca11cc46d88bd106a21ac8b8832d0dda0cf412082352c721aec289851526861d7415488130826127ab1cc7192216226487881bf0bde042cb1c560f8aba583c2b156478b0e1572b22c8331091590e3b082352ac1590611a8760ac7f1c5c692563d8e32150c6924a938dda2a4ab1dc5872bc953fe239849b093e16b415494ff0ab92a4e5499472ac7305a43b1d1c10ec5457e8af8700ac6f441c9d75157a8da455cae2861900361cb4b19563599ee4f446a490f11ac158ce0d481ad01e6028ab17c50b26a5586e28790f09a8f1c6438b8d46aa6726243f4833d0d721acc99053a3a7461bfaa8dc7190e2e344a211c5830cf2007404c84232a6551b636985f72b8928be1bf837306ea51b419b8a2ea7a335242878d1c8e6f541c2c1837f0e6e05eca8d873d06e60dd436a833900fe15d49e880990359552e063954aaadf120425d551b8cf255bca554737883a1cdaa81c50d26a5538e84e826920d551b603e801f2c210a5eb018370845f008c117829701b128beb0d9606936301f401495c48e6f19e451794d52c4a51b439b89b1139626044cf4ecf8202466a517d5070b0619e41bf87552a1a51b4a99873701260334a8d8a2f097613c4aff820906aa0584748891b127a247429e962c94f33e0453ad0550686429252ed0551d9e3ada39bd5070b0619e41bf95332c5e01ec04c86cf0e6e538c1b84a2f8dc22a045178a5d14f229d4287832d0caa540ab17c5830cf254ccb17807b01325734b035631963e486459054e3a9c6033c14b9606ac5f0dfc36886d50a3618640bb9156a8db00c400e85f528d957c637a839b2bca460c27785a9018e57c2b0fc5892b4a16d4239887f10a6587ab16d2190b124cc2b15c48b2c53139c2749564ac3f31a4572961f0a2245a2b07c1612c1d589e2f486830ce5589638c871718e5588e06983a322e558862c48c6aac3f31cc2c48c68ac3b1624622561b819e0a6ab0cd61915be150463156198a9214f456d561786fe57140d481ad003607e4051561586fe57fc1b981cb0351584e36d91f6ac230dcc1ba807f2c05583e2c39544ac1b01f403f8374ac1713bc8965609817a031c1048faaac0f0dfcb0180332c0b05dcae25603866e0ce401955ed86ea0dcc03f86cf2bd95516aa295e4ac030e6c1eb55ff835206b40798208abfb0c5460e55fb8e321c5c6aa55f98b12442aafbc7190e2e3352afac4732b4926264678988aa6754cc26155f385e20a6aaf8c1d32a9557be38c9116abdb1d541cd917306ea537e17e8748a7a305ec1bf950709061cd439e93d129be45caaf5c0d70b5157a61b8916b0dad579e09a91b303d957963aa839b0e95578e46a917f21e1577637095dd1a8d575e1f78488ab9b1b9419b85f70dad56f63348616ab4b162499890e4ab431c5caeb558b83f20f62aa4d5490c2d55a611c833caa97034c0ec9172aa1b19e4a8655078dca19e488654f584625582a04c1610ac50ace1bf87d710120eac1d9838703b60dc40d7828101060aca1d7c38703b60eba83fc88f133537feab480d89707020c0d6458b84861b8438c9354891b090c8b8956080171b84236800b08020fbc24694c120fe1074244858b01ae031426e8325025e2d845c58b83062a13d46ff88e2891b002c1f7837f083a12342be817b294e527c0d6531d983a493611c95609a4b1bb4aa04bb38e32562a41bc85d100e0eca005c46d0016530483f8bb30b1604bca60907f176611b42c58b6117060c5441b8d25176d20de5c584f50a861984a47458b97f233ac5cc8cc90b16078c18a924d106d2ecea608679263a50245d994f1825e2eda5d9c543025e19e45b08b83062a2ecc35686b90e02231446588cf0fc21da4407833d075608c41c386190c361b2c326874f299f1a0434e4bb38cf25504374950d1765502633c8bf9173233246948315299e1954a78507f9a3604bc5d54d258ea252f4ab28387074213a496a929f0d2208c433186168b1713d4043849c80170dfc005857d02f615c436886d522ae186433c8da680175304370846d229e552c005848b091a035c06284dd09d200c41fe83252a0e55943d988d522fe5684370858b2b4a50223d9c719181a3354679831509ea37fa2c5cbf91a2633246758d250e320c5427a865526b5002e33c931d2a965304370846d001657346aa400b8cf20dfca7a85430016303466a83150b161ab435b86b90e02231446787b30faa1f844078083067a0eac1598231070e0a04ade86188b1755043748a171aa1002e2a185830cf212448a7837f031617f4370835b010211b438c850f117a23549a988450fde45fca8790e52636157409881230256058403a91bb0b1616340b481a90f4e47040ed8821102e4e4c27b843108220f7c005848f0176035c274917329c60e1c83f8346a9eb1b842368d130e3223548bf94f4aa9753041bf86e10102))) (q (ReplayFast.packedGroup 6 0x2b32aefd18305fa0a6a9a8cd0f17e233049a88b20996b2c3c65a8be319ce4d4636e965a94ab2d34567840914a928ee9a888688a270c04a0e400b86fe002c2be851302f61b9466687512a0e1ccc51d8e238b4e57fa6fdd5df12952a5e334944a947715f40bd8da70ae528b638b88da82d313d451d400b8016541c3a8816890171da4405400b80160dfc2899625145a31ec6368c4918ae143c36f95f1178a1d4461c83152cd528b6af89625145a313c5e58c5d187e13d418a86df10ba4d6cb0b887d0c9a1a04a2595650a6a2a5a516d62b2c4a59cc62a8c33177e310c18a847309ea28b47118dfb2796040c06b8324ace71d4437a96250dbe59cc6238bc3186e13d4b0b86810d06460c6388a158be62852b39c6df2c4a59cc6188bbd2cb62b5ab39c50f0dbe11cc27a96772ce619a4a259675178159de334944b186a59d629a95a4ace7585c88596718d02161cab2566f81ae0bf4a03548f8cc20c64a47566d89de16a2b35c85d2216201c2c383ab070e52f2a03c755280d59a608a814499771b7c2a2957097d72fac65d965b1635598e18a9662accf417c2da56658df21d22b31d617222e598634083872305597e38c847309ea4cc4ad28587160255943409616acbb55ec87251a388da468a65bd39f0d492f9e5f38b132cb632da998d3310ab9596e0f3956daada1c72b2cc4e70915595e188869caca746c440f5633862a22c2b0bc31527d933f60f3894a8017002cb2987592a0e595c0bd857d19fa585c2be817b06fe1b542ba84e709120074b1956578016594c1bf95f0acab219c423947299e71c6438b8cf2916b220c45a546d82f615f4a3656538a265946334963cac9b161cb25c3872a5528c65908a31062a2fc2b21cd132c8304ac59f563d86a2248ab1ccce32bda2c3ab1ac053035958866848b292bdb14442c49168abc31b8438e87e9249a2f9aa7bc4730dc21c5c46a889511b621ac38e87e90bd253dc33886812aca460c2c383870aba445c35f82a5067956b62009352ab5300b4018851aaabb33340bd95f0aa93161ca95549f8dc25922a36c6d52c29457e43c88aa94ff0c3c34e473784620ada289c73702d2002ca6a851318a2317c63e8c8909ea1c5ca4d949e8a2705a439b800b29aa144ca58854314fe161c8af93a78e2e4e9a8afd15f189d29fe1bf817b28da15f42b98da714fd52c662e8c530e2e52d28afc4f50dda457a289c00b18f61c5c62b94d50a25002e0b4817b06fe002c666c39b2bd9002e370873702d20dfc0bd857d199a5524aae800b19c232f4668871709ea14dca4f400b8e6e0dfc0b4817b199a55242be86e12aba56a427a800b0e2e2174403949f0a6e3014a52c3152bc1527e42e887d02f615f41bf93930b6a076c2c381ab294a527c2b9400b8e6e0dfc0b4817b199a55242be955d2b5213d4afe8d430a6e002c2c385b52962221a005c00b0ae556a63708bed2b5233faaaec6e11a522fecad48ccaaa933334370816902f615f41bf8c171ac256a466d545d89ce1222666c16902f615f439b837f199a50e42a1931d0a86552427a90e9119a51740d45549ac7e32eaa1cc6e102f615f41bf94390a7a342465f95a917dd333639b837f02d215f40bd86e10dda5524aae85391a6a33345ff95a98e2e0c5442e88072bc155763709321263a1c5c66c554986fe05a40bd857d0dda2fcc6618d03062a5344a3f8b22a9a31c0446794b1901e5782a1cd31d2c7e332298ec6e102f615f41bf8989101e58cc0d4801b03b657141d686d5070e15d4a588374a523048c43b4cfd82f615f4aae857294ff58cc0d6805100a6186228ac71710b905a60b494d50a2a31d42c6cc552c4a2fa4630451582d2145462f873718a231f4a6a850f1912588488545158e6e05a4a6a85152c4a163453f8a2c952f161c2da4a7f8a8658949d34a2d988611cc46d886b2b511636b12898118b9149619a92910265145662b96250a272fa463141698e6e144c0b486e12bf659246074169abf61b8446d88350a2a143c0b4858d0a4a28b4239910b0b5a147c24d4a2d8dc222f48b8924d17d91496afd851502d2163428786e1117a45c446d886b03160d6c67b8a8314fe305c8859561065a090411a8d370a4a58e22c6d4d11ac105a628a86e12bf6236c4358bb3024604c498e95ad02d22fb423990e5180905a637095fb11b621ac2878401065a22f48b8837f03160d6ca0d8cfd21e2100c885816100ea161c2c68a2d02d21b3c3d38a970cca50e450b87210e5a1d1c3a581a9035a1a3434783a3262d2a5e54b964299fb33f42f986652a9156b6200850f0dc257ec45e917111b621ac0c5835b19ee2a0c53f8c172c6a100c8858161037e28b40b4832b067a59043d3531d8dc257ec45e917126391456afd86e111b621ac68e8d2919da11ccad645138a2614529a1c2110ec21f3414545158a2a4d0c2a1963f0dc2303419689890fd255a2aeec7210c3553fe10f95f2a6871b84a8d964917e114566a38d0d0dc22fa469545138e6e145428951bb8eba204c2084515ac7a14528abc5f30c2d28b61bf91568a2b28b438c86e10a2a2fa43768bff0dc21c645f488db10d6143c8788075117a45c446a87eb03160d6c09591bb065a441419e834d0be2090402e963897d31bac4de45158dc21c6428a4a2daa2257724bdc5870e95158624a86a08a2b22f48b8924d17d1144e38c837f0316) (q (ReplayFast.packedGroup 6 0x3362608c6f3182133662c48712982304e43894b01ab16036253ec25d1eb91c4e9a8855e87ff224c3e390e085230a441ff800b1a2e0a441ff800b1822356438b86df117a45c49268c7685230ffc5808c7b182a090c3898d47065a1b7414847138e260dfc0bd8ccc8e270ffc5808cd9182a0dfc18a871318f6090c53e832d253e519c1c38d5d23061a3c8b98be782e6301a389cbe707fe2c0466c83ff160230541bf831502f631ec1218dff0e2656fc94f54b98e2e52e2518c7170dba28c49384da18cba0c646d09006a9ef224c445880f115a0eacb30869ca8d7090c196946a96030dfca7b95f11601585638b95b4ac13052c298560586fe00b4b02528d8de651aa603c751297a55ec2d44b0187fe1b7438b85e729ee4a345808bc5180e2ffc28795ffab3222f2580c3ff160257e6326963c96031c5c36e957f160230e2946c6dd1a1a315c68195f90a221bcc196928cabf3558c5f954f782f60dfc66694f6abc32214a5954f78afa05ecb0494f6abbf214429855b98cce512aa81c5372a05566619686f31131549e19686f32a4d55f60b081a8a97311cca5c555d89ea4e4a871c3190cba1a72518c46d062a1b7438e87dd056e020c87188bf111e4eac33684011462585a7f6c70d1fd9549636e885ca9ef0dfc0d495ff01a6072c8b954cf8bce19ca9ffc23f27fd521e38b9598945f0e1c517546d862a27ca1ffc37f2aba0ffa9ffd56127fe401a9adc47708f221da839c7190e2e3032711c24319fb51948034b01862a4e9442e8387115a533c8c1480b8e321c5c6a643b190160ec2518c4f109791c4e19b83692bbd0ffe1ff871300163b0c29a8a310e321c5ca7b817b2c8233f2518c5350dc2002c71194f702c228c446d88bd10d645c4580921902562b1cab18b30960304ac59d956104862b2257fc12b160128c657f86e111b61c744358883101e58c40f383b314620c54b3d4aff95fe3302711c37f0dc2160c0bd946d267a37ee2c38dfa87ff0ffc0058c810dba30fc5e5831515ca31a40f38c5d07661434403880910ba214cb12916928da161c99e4cfd9a12546c6908d1319922ca42c486dd19f9335688392188f6717a437886830867097431643ffaa4a05cc0bd807d0e261d4466a87b306d60ffc2194cd58ea2035cabe47b3aa4a05ec9ad800b0e261c5c76185351c461b7c0bb814502c23354abd838706a2248c32686670f660994a438c3d20e6097434184ef20b541ce61a907315a955ee3a8918309de52f2a43c717290e4e945e05487a43221ac516535b858626ac2c489a49c472b6461981e726b533560b9817b19aa05dc03e87510dc616a4abd94bd1c46105c20f851b290d388e0b9807d0b060dfc65c8e23275155f61d084338b5252f21ffc339066e58a41ff8417083e45021ffc4fb01a21b4c36a8583097a0264b01843307fd55ee2d486912ac937fe2c1953506fe26c4ae2837706e6008c17d83a31bfd54d62d284810ae5549638994f786fe5824b1185832bfd4d6e62c8c5518a61b74a9a4cd58dea1b8c66a5351aaf614c2711c0930979335665d956519a7139c2d44cbb89d2505c2474cb989f6549265ad31b186349ac33842d380ce0b4a5fbc24305212faeb2a93ae97cf002c3a886e306fe2f9a24dc47309352f9e2be8be6909305ecb0a484388e61024a3988431092058444e957d06ed1c4e1bf955d0e252f5611f832d28cd295627a935a8f6731bcadc8bc28e2729543898bd50e2e1ecc6894be78cfe1cca5eac71314aa002c3a8837f0dc619fc399857d26a11c4e52a875100161bd41bf8713289614d43d98bd52c8631ca5eac71717aa57845f3812b16752f9e7d3824302562b225eacc6f18c2311c583c4092a051ece1bf817b0afa51b4711933c8e271b7c371867f06a20c8439987130afa11642298b0719aa2cfc60687b32cb52c1e36f871719a62f9c20484f5215d2956005871914aa2c1ca258bd51a42588436e884f11a92f565ea85350e3211cc5f58bf70dc2235442e88bd22fe21f48b890e52cf6558c6824bf798b2314c36e85112bf12fae38c8cc5186632fc36e85e7065a14449214bd5988633acb1c86e110aa28b2583c7190ea21bd4326866706a21c4c29a8cb517aa1b845838cc917f2596c5944b078dc21c645838bf710ba53dc43e967a97ab155c62984f52c3d2c1e6628c3317ae2bf636e957e94ab2954a25853515fa2f545838bb308122f960958b4c960f2c1c6404bd5a8962bf429a850f0dbe2f545d984092bf231925eac5350a1e1b7c0958bb3221610242c48b30960f10245d94afd8a6a1b7c38c8afd117a45c458381e7025658744a54b07962e2b5cab18ac295fb2bf40958c3094ab1d4437a864d06a21c4c29a8bd5160e13d452a8be517d62d3411f8ae497d71c6465d4be599ba08fc61f4b078dea1d441a887130a6a143c36f966b160e597c38c84f519752c1e583812b18752f5636f871917d62f545f28b1715ae55fc5614be58dbe1c640f3953517c92f5665c8bd52afe30c2b3dcac517de079cb3cc5890b712bfe57f8cbf2bb31444aec4cd38dbe334ab3ad5c506ee00b4b3a4be58dbe596c5f255d98b12576490c567787ee10dab3ac0310a3608b2ab8c6dd2a75295627a871914aa1c6436f85452ce655c466e5673881251cca89860a99a7334c59d4fa78e2e1b7c89e8fa699a73024b2d8cd2acd71024acf565facbe) (ReplayFast.packedGroup 6 0x1b8c4d89605182a59d46688cdd07420e1c36b871914e234ea6a9c40108da32fa538c023004a01840338a710bf534ee0b9837f00161b8c4d886dd1a5634c49d28d35987e335461e4d31801605cc60c837f0bf2581c04c8d310b4224bca3b4d318ea61d1c785868d125d34b628795aa9a570fc41fe8cbe94e3154c2808a709a4b305400587532c0a0dfc4d8858118ea589437186f52cea33446928bc30ea61b7461b83152cc620dc27881db0aa61782692c39b19bb57a43a44cd98dea1be4afd8d55181e354c66ac64f0d061492668c1730ea60dfc366851b004a0fc41fd8cbf199f0e84a6f8370997f1d4c2c08c19097a065c0498f0b0b42036260cc50509fa036260ac00b0ea60dfc4d8858102f616741b995c52af252acaad83a10046369c8b6953501b1303693590f0980308e44df4bff8db652d25edd56b18192a3638b95e293035744302449f8b0e1d321c8d46527550c4e121832d25190a460f381391e71004e041849e8017004c00583130522345c6ac87170db62fa469843138522004c005837f062633340b0817b10160e442a186ed13024c8c6928c649303550463743918016004c1bf8313199a05ec405816105221b6c68788db10d60e42189c2910026002c189898118321c5c36d8be918012606148800b00260c4c2a18bdb151a202c36d8980951b0dfc0bd857d17d634ec3758a8c97d71b6c9d34bdb8db6337438b8be9199d2a3618a94d086270c4c62c4391a4323412189c6db1a421c5cb248bf48523004c148800b06fe356c6918d650dbe1c5c1898ccd02c205ec6a79107243234f2189c00b0522320c6ad8c1b1aca1b7c1898d4f0a1e2f6c38b885d100e22f48b888db10d6337c5478a8d15220cb4ab0941b048208d46b181230df20c549d283b3071e0e440ed81e917d605849ad931a97d70dfc0d4917306ea1c8ca6f4bdb99be1c5c5ed43138dbe1c5c42e880711b6220c45e8cdf151e2a341bf817b0afa34f429b850d2b3204c409185ef0be206a43b081db075a16e41d9838f0722163c189878697b70e1c9d24a53a41613e2206d0730dba2f7c5ed85e7081926a63f195c89313558c62847138d5e1812292c6dd10ba2354a9d88ad112a1a7415294ce890743ec381410d8d021d3a009c10d06fe120c666817b0026351c36e85250dda1c4c69a8c631a56179c19691e88e27120c009837f199a05ec08685250a721c4c6a38d248e270434241837f199a05ec00985250a721bb463d8bc5047656fa292cd470dba0a446b08d3718fa4f44870410d86fe120c666817b0026351c36e82911a3634745f98d031a1a179c376851128d6315a009c48306fe33340bd89890a4a150c009810d2c7e593c696440d8a1e101e3769588821b150c1bf8ccd02f6058437593230dba568460682432a65004e2a1837f199a05ec0b0839b0eaa1b74b1286ed002631a463085e70a1e294c432889f1172157c195858706e21d3414086810ce5004eb128543264631cc2f3850d0a860e6c36e837f135226b487488c50fea227c45c852106560cd40868409080e10341b88013050220b4339867709aa11ea292c98909060dfc666817b02c21b74148818b2bf6149438995cf18091c4e28695fb0dba57fc2f38cd51aa91496afd86dd18d631d44e689c91912526c28685892432179c3798cd917d61c4c4338407081a04ec29288989313120c1bf8ccd02f6058436e898917fe546c36e94b50dba573c5f74bff98aa314c29e921910ce2114874498986fe33340bd951b05225874685448389060a444c48cbf19a2305438b8bfe982b305469a82430a7226fa5ffc6dd117a2fa48b8956317fd33462418291131232fc36e8c7b18c61c5c5f44cbf8dba0a446b08c1718fa1974abf49899a3634745f98c572a0a340a241ccd1197e1b7472c854309062624a998243145f41cca804989997e334472c84830a861b74148800b2c4a4dc48fb44838a861b741bf817b0afa4f6c98e89891bfe203c36a81a9035a15d40ed8099090628bc1d653db86fe05ec2be85430dba4c845e58989101e529272cccbf0dba0a441bf8e592bf64f6c45e8885290614dc6a18c050486147c9d554838dba0a44afd837f27b622f48b895c929062ecc2ff9560a9071b74afd88bd22e2572428795612b32090c60253dbabf61b745e68c6b18ea526c6448a2d0b1252e4435894b275e31440ed816125bd39666688cbf05220dfc0bd8e5927b64a7e60e95fd065a090c94f948306794f6e1488cbf1cb21b7438b85e7117a45c4ab082432a4e301272cc6dd18d6526c64486f30a1a1c5c2f39353220a10241958dff18a1334665f8cd10a861b74a5893db17b22f7c375850d0e2e179c196865b1cb14f6e121865b0dda4f6aa58cc3f26431bb438b932099a332fc36e829119a23384620850d0e2e43862f395fe997f0a4465f95f121c252c2a82c2430bce196c37590fca963546c36e94390a7a314c6848bef0cb655faa1cc6dd2a0143861488cbf2be21b74a5894391bfe0cac870865b2a02541438b824317f137fe0bd8dfeabe31b741bf8d0b17f634a462f87170486587418a95f0ac3b05840bd8cd51a2957c694f956129070e1c3f283750fb20a041574cbf999632fc6198bd71992520c37582432b7f196c37e90fba1f6401a990c6dd264156362a38539165d4d46ac690f0a1c31524a5d4d5d8dba441a66cc6f30272))))) (q (q (q (ReplayFast.packedGroup 6 0x16e2990ceb7029a3e0298ec2d905ae0c6c150531585720dd2985c09129cd130e03d808109854b1e03e80810ae94b0607880a2a547055c0a58e4aa53f0e0c0fe9302a51b17dc1238614a4d7071c3f9525b83960692921c03302ee58428fbc54919c90abe14282aea2eb45d49638e66a3d7074c0d2423d847a47b28f4c281254945b603e807f06ed45ae39281aea18f0204863514183b20dca883c5e9050a19da563c179158d43ee142835ea1e3015430950eb80864a8a870c21f053d434614290f8a13b07443f9506b805a4c5276aced520d609bc84e50c787de00ca861c25d1a31424e084813ea0ef39bc72981571e7d39be0a5814d1cdd417617d82a09a6b34d45e6503f8cda0a327e8c6e129a93c2e620823917c13a9e17f826082e305c40d481c9023539662be851902f23964a2e85749cb315f45ef8571091205e48a04dff9a5a567468a4da782ea15c26d0c03900d9305660a8e7b287e40126acc32f27a509f611c827c9aa708e48f64d3b822a1b5a69acc2f050a322266ec05323d5305666e8c149a6340fc2968f4e9a5f424c762826f20b934ae18082609a4b431c8619055214a42e475b90d11fa20bb431581bd0ecd337613a82691d15336675d8cd1a11e09bc82c4cbf813a502a544c6e11511305681d943f1d4530462c0952297ef0d443884a778b0629da54fca9f207609cc7514bef8b0643aa5efc57d0add1a8e18c86a297b71c348574bd7812206aa583c92f01b202449854ac78a3215c254fc27104f63a2a4dec6db137926c612e8c2a91630c644584505863231021d7c38501220c7416a434f875e14e42a38b2c8627145c244422f845e0d3c29a800b0b021d6c0fe85e10a0a0dfc1cd83d913620c4a517c2f70e9126c696091828fc713ac23444838fc614e42a38b34875f2c842a08d00869f0d3c11783af090614e42a38ac689072fbc2a08ac4875f120c1d785e70fc734242a08b28875f0ebc62982432805120e29c8547166a2b6c32d8afc875f1bac2a08ad9048653aa1a7c22f069e0ebc4d8434f845e1b741bf83af069e322467095630fd24a7c0bd95fb0e390d3e00587170a02002c3a985350dba16041bf85d70bc2161c58385a10b3a07ec3f18d2d1aba157c0b0848306562fdc1a7448386e65714241837693632fec602853b15a11f8e68a8d2f0a762d02389cea706791826234953d224913060bd85748907008c9c8440d8bae17842d0892e8567179c338422f845e0acc37d831380160ad63ad837f0c110ace11782b30626103415a87192871103636a8c1100150c4e990822e856b2f6c63942b3982a08bc15a86dd145e002c2c0831505650ad61178c15056a57dc32d86dd062630fc5ef8243117a4d0444287128627196c189840d17750c4eafb800b0ea60dfc4d886dd0b021494abf8681186e34d44ca86f9208230d43a485870b420e844978a9f15a90ad632d8c3319922f5c1218482856743a442282b2845f08bc15a832b0daa002c608834f062657ec3f1833d048613023f1c6dd0fc50c4eafd8d0b17f634a468a851106250d3eafd86dd18ea32246358d2d0bce490a15ac2b500161b3c1a78cb583fa16044d4434f8eae154c1a743af875e002a608c59d26792ff62e5834e979308ec6d04b0786fe05ccaa54a9f8a1a55f46084a318dee28c2538c511182120de0ed883694631d5c2a98a2d8cce1c3a4d4c7570aa641da189c5e7062526268d794b290870dfc1d1817306e50c4e36e8312875f154c761422f845e0dfc1d782b513122fec60e884317d926261d7822f056a34b438c86dd06fe28b42f389a90e3a22f43f48a3110862622518cd2d0e3256646854a2d9a52565c67f49a9875e08bc15a837f18be210c62843af845e305415a95fb1a2a34bc5838cf4856b0dfc00585810cfe548a117cc15075e08bc37a8cd91a5a0ad2304c1fd07360d5c1eb42b5982a1bd4afd86e70dba0ad460e85e728f50ad636e8c150dea57ecae7422f982a002c3a9960506fe26c411783af135228b415a8bfb098304ac56842b58e321b7446a917f117e1f644478d2d182a002c3a9960506fe26c412182b502c2157c2b1858708da1d2c3a383a10d02182439385010b023c2c0cb84c08c1305cc2c08cd10dae178c3048401197e2a7c5188a08856b3054005875306fe26c41b995c506ee45b4b3a83a10746008c14093910e4e306415a85a101061d1c2749130945b0dfc00586e31362581460a967519a21b5c2f18a2d14e2143cad84a7182c21c643a986dd0b0223548bf855f0b0e5372516c7190dba090c45f888f2bf218124d4c3af182a1b7451695fb135128b660a800b0ea658141bf89b10dba1b8cb3a8cd119ba1b5c1c385e32baa1c5c5168bf117fa0cb4379925a945b1b74abf864d12df154ca2543af982a002c3a9960506fe26c4692871912de0ebc117c1fd199a0e6caf283d902e60dc43a485a11cd60bc48b5829b004600c410f822f1832146c247809319ba1c9c898496f8dea1be46448bcd19aa321a1d7cd250e32002c3a9837f13621b742c0896f18be32245e689cb1a5a3104516886b10ba2ecc4038401062a0ebc0b081732636157c2368587197e0e843a543af86fe0dcc1d781a892df305400587532c0a0dfc4d886e32cea05840b98cd119ba1b5c1d085e314e22f2c5df896f0a1e34ac6988bc90c9e1a0cacf8d53196929c61bf800b0ea6) (ReplayFast.packedGroup 6 0xc9c60a420ba19a14a485d40218dea0084524802115022962022c6cf0d9a05ec99e837f265500860228021058654cc4e54021808a008437a8a5880431bd402280210df22a64366835311ea16245358587019e0334033806500c61c047bd904f068608541d2933d12d2082c7f7470180ca018c296825d1ea119660338063217214b47c04045804219644ca80450b0e23d4366870113f227d4097894f267a274438d8bfe8e0323d44fd858913f1196632c804511ea1c0448e858912351c0637388f50e02233c40786fb0042033405f806500c2079c10483b306aa399c1378fdc8cb3196437d802100c601843d7857d041621242aa9076909323bc09789148f5f1b9c47a86590e0223143fb80450b0e1b342b881610f5e078c4a188490712237a4a1c021008a1b342c387af11ea079c0f186fb019e03341aa88ef267a0e944828389042921264ad933d13b51ebe3738701119e203c9804659808a161c47a86e70d9a015c47490e9118a233446787af0fee220c40789a50b2216242c789ab0cb20e1c1c7838913224cf44a381e30b7e487c07787850ef621240b09325007e250c24892170119250e27a899890931b3c36685710e620dca32cc33f267a15f44c88571068b0ccc8f7433fa31a251a10ac06700c63ddc296909e808b1bec010804506aa0d1448d4045842a1b9c47a86fb00421c04466888311861fac1aa80bf019a082436780670df20cfc47e890b125a0114991873f0e8623bc318890507125374855862b213d18c62be8848867f1bec1aa8e908523018c1488994842b008405f80cd04121bec06880630b521be41aa80451f0604e447e40458db6019c032806300c2384c7c190bb20ae3ae47fb852b02a224b43138406804318c4a9a86c311ea03440668755149201142d48743067e008432c86cf22a61b9c37c8701119a220c462889f0d861b3405f801513c64c3c2bd846d2292027c4a182150b71250e4a6895f12c6441c4a149e38e02233444180bf002a02842da85b9042a13d44a946598ace54b2010c755008a1d0c37395350df2292438088cd110618c406680d10b520cfc46286590e5e1cb447a86cf0d9a034406780cd004a008401184890aea060c1b8829b057a4dac1ec46598e5e1cb436d86cf0d9a033c0668021004619f414d8371030615d423693eb0cb10cfe36183830eaa15f439986e70e022314366833f0982278c36d851513d1278e36d93ea867f15f41c180d1004a15b40d68335895e1222022c6e72a6a23d419a86f914921c0446287f70eaa18c4366833f008a275c2be8bdf0ae211b40b094d10e9a0e1c46f865993c6524c4f442e582ce486210ac06500c606340c98ed8808b1b9c37c8701119a220c46187eb118a19641c385b50b7203b45328719109e1fac43287f70fc21b6c02b832d06920d2c12e8a5113c61444872921923da4a94297821507ce134402282e5290129968c28a648cb31d543a686f929a10cfe3aa86f907360cfa318c33511ea54d432c8630937753042b746598cb214f42a4891a8cb3275c2c387550dce1c0446287f70cb226ec6bac91b0256288a4ddc5890272247232cc6f90d9a15f499e857102c253443a683870cb2237c09c890491bf0cbc1b0465994a2276c32a88de8c630cd4a9a86e70df218c4528832d231219649f2834c8c631d5437c8587066a23d4a9a853d065a4f9c1c3833fa9a21d3219ac9a511ea0cd4a9a85870eaa14f437387011196230c44d87eb067e518c37c89bb0dce0d341a386bd070e1d3434086590c590cfe37386f91376161c296825d0a7a1c0446187eb1196226c19f838707362644214c33306910cfe3aa874d0d0219643184335aa6a23d44d2853d0dce0cd47e788c3133e213c286852e866b23d4a9a94630df226ec4d2853d0db61b9c03280610e02230c3f5884f085214c419a8d751d2a1cfc3a18e991d1a189419f876488531afc295834c866b1b9ca9a88f5134a14f437c89bb0e02230c427842911d2015c29891690276267c19a871713850cd629e86db118a230c46687f5110651042dc803d01ca01b43b7875d066a17b43b254638df2518aa9ad5350dea272aa9ac6f52a67290c095893ca46f039491b552d819a008482487330706060aa93c1db0a8656ea9cfd39f0dfd54160338065209e14b482b54eb829a052c73954e78e360cbc3b254df9d1618ac75854dd86660e241a454d7a99e08c414082d0a9ab04e47ae54d181a2033c34854bd880213c42324a819492290c29b8a80a97315fca6e48c1829623029adc75526b52fbe04e8bee935315fc4d444c18afa13024bcc75b12f1529633e94d6a267076489952a981c24aa29c6c0f327194c1e06f9306a8f71d44a524ac78afa2b1a946c67b25195086370952ca8371b84a3d52618e2e506a90ec71924c146560a7921c942b06cc8ca45d181ee174225fc6f7142912f625f872d09793cbe02283e10c02147c20948c1836a424a002c15128421e744608011000a3cbaa5ac31d063603629d3c7530af24e9aa58c39b07b20c7466654a58dea1d1c18194bca9071a6c9cf946b8dd6150437e54658df21a3c3a44cb7996e28ca97ed2fd0e9950fe2d185dca87304048f3540b8e920bf46678375022e0612a01c1ff27554f6e240856ea7a30bdc9dc53ab873e0e7406c4de58ea60e743a482f71bc94e9e2ce85dca6b70decb00532383c6)) (q (ReplayFast.packedGroup 6 0x54f65cd812b16ed54ee37286e30cc2197469e55358a8e2cc2557cadb155e04bc58f421b808e086a1b2c32f050a0d92219c6f108654e8e82c8f85068642a28fac5e90d0619549d1427da3ea09f2a99c1cd038e551251cc683147224c2a93c38921ce0eac140954e8e6f2d1c39b8b430cba4ffc56f551d8e36445a513c305144d53f611d9006a9930fec2b4848ea1b30e6c1ea4bdb97b64362a06d34f29914f4614a914c965f45c4a064b05847e260239bd50d0cca17cc37c8b050e6e2d243308adf06ae5474196908f118a232c3f087692ad21a745658681251a097c3214737960a2c5433285f3152e12fc29a8b2f0d022c8c2868b470e2e4f44a7e8acb0dbe4d4c45f840109321f6439b8616a9fb2cbc28685350be619ecad68612a7a31b7c9f64b058be6199418c8b050dca0c44565867b2292184c2008b2315be3e8c9e89527108e53f459c952d8e3222f2a93d473167253f62be8ab2a7a314d4a25958d1691450633d8614a08f03e410144bf8ea212fc8c1501189de4f42743c1d3228110a612e84289c5f40447178e86a0234044137826b204540468088275208d425e26584cf212d535e2d881eea9a3016407382dd01755306396872f035552f601880290046006c1bf8296a90b559495a9182a2c31bac2c49160a90304240da95e6a8c715e42c08184a8a71cb439882d4a8570f8c23e942b08214b0602592c09527150c549544d8a2224029f3c6ed14653e8e36f86e115b13bce9f38fa31de5511633c861aa7cf064c77953e5832606347774d419a822d4c29d8d26a79f14a4460536b836e03b43c5532b8d2213bc3a5532585fa0a82987c6f104ba53723b6d0e707121db2974d2e92052423c1349058a5d34ba413b826d20754ba680b827120094b8e3aa93ab0e953c1e2eb81010bb53bce783818d1de54b6601781429f4706447d14d638cc2358a94ec2390476320a6b1c65d0cae358a509ca1301b13c661378f18a3df00dc04451c9821e04fa8dac10f02d546361c181aaa30b08b414c517389ce15b4a114eb98ab23ae2883c4e7284543b60da8151246d192e3a2864aa1570b848da509f87ce1344216506383ae4fe27fdc4dd2bad0d8619983609fef075c0a34ff580ee01d47784ff3a09e0d0c84f4fef90361e0279dc67b0c253b6607c81c904113a663ab85e09d2b03b494e4e678be6198c30a42f9844a0be48e14e13a35201340619124822b23d4132811525d135d627283f5086d33461f7945c97d3136c26785b49533016c02e834c950315e42ce857094eb0c04132498194ea1abc4c04a75aba61bfa535c301279d101e370840684a70154932825294cb161ca9343fd8da215c42ba83fd28b929662738486949329245658543158929465fd8c170a8a2b42524c5490a8e2fca438c59502d61e944384a3989261a6a120c24123d9289e2f3888f113a535c30249f5a9fa19c24f4c055218d278e3ab85530e1d276ea25853510ba252c40385872c960eb24e8c71b2a6126ae29b88a32c8a51024ccc069153e33424c8c5591f5d25ee31586212179253e1bf83730d920dd403f910d0cfa45ca4a6c2930015250e0e3807d02024722485c1c7030520b60d1945285170f9c268805f00f206ec3c58785105a47643bd847b0516059c04749058cfa0c8247ad1a104c523be01c810b031a039496c816a91d3124ca424863886e00c4131478f8386149c849476389ae4aba380c4cb0a524aba09bc799236204da32cc4d107ce10aa2ffc10b036605aa1f2c11128dd0cfe050801d09110cd601c878e85230f141dc873284370f8410bc51f081d082e07b84dd0952028400e8486804b13d44024021804235d44d24021804223d40338063004a082c1618751289647442c3874b042e1c0410b82c311ea019c032894d0b62086c09c852d288a418a10dc06500c601847298f591f2a4b8ca264217819a02fc51c420b91ea086c10b829111ea04e410d802501a2033405f806704120d544858ff50cb2082c0f185a911de243c4a1429191ea086c10b8139004a01944a1839b06ae29d210dc53d0a7e24f210bc02500c60d5c7c040258de6008447a80cf019a015c29a855505861d442c385910b121d2c1c382170272009447489ab133e1b7c2868291074a26444bd871b06661fb445c87f70fea51040948127023a0f941b0835f02d6086c3b14291804223d406680bf2bca08244ca8291121e079c4a7833e804b085c09c875100420b0c2c3874b070e23d42c486f3065a0d2c3f687f70256289c01087510586161c3a580cd017e218c0128ff32bca082448740258afa0e1c06880cf019a00941ad88df074a05841c181ad0ae60cd49b242178ea2008416185870e960e1c47a85890b2214d4379805711fa2394370832d122a14344cc95e5120a1c6c4eb818b024604c410b833d26a6441420082310bc617fcade8928842f1c6c286832d0dc21bcc3ef87e70fd6477c3b2884b0692237ca20821702d60f943b1499991ea162448e80cf019a02fc10483a5121e275a4bdc7550e9657941c3899106660d2a4b4c38712f5250e47e893d128624124b1c70d1e81257ea958554929f14fc0338061100e202440687f5108a220c87689cb0e1a267ca2094bd0b7d253603380631e7e14b47fd4947847e519a4a1c71b0dc22fa448a484987160eaa3d7c6fb0aa91c0629385230b5e3cea10ac66904a2) (q (ReplayFast.packedGroup 6 0x31c4c9816312b258441de88f2818f084c06380bd041201ec03e88f3834a23ca109c085019600ac1098a31086d19be1bd916c864b1b7493842878cfa444a109c9eb010a031c0138aa314b6050c14389b912da25cc5378325070e3a741098a0d0cdd0c964dc896d0a220c941cd89ef0426059c1b08a0d2302158a506d5f708e635c2337c08100fa27bc4ac81671f990c9603e8e9d13de25647e542879546283437980c9003e02f4040802b002e01f437c875312e629bc50987490c7e0a1c1c489ef1d6658444c783250e5e0c54afb8f6c850f283406480bd010201fc03e8287131e0c9418a8f6720e23f24848903d1bea0d04337921c850f3acc14389ee9427283438b80c9018e0e1c1d289cf0dc2284c1be9117060a50126b8c67d1441284e4e786e1274a263a4f5c085019600ac21b46418d9e1b4c3204287939e1c6c370807b00fe54749bb830504620b3a0b1c38106f6084a042c085050e058a144cf0103223e72143c289050e0d42144c01f018e032c05e80c914260a1c32680c9017a0a22143c64d050e25644c9806a933309cc13d82792005058e06580c9018e007c05e807f00fa19340b18999137235c44f7800b229a284ca4889ea9ae32a8c38b808504f20f6c4e749998c9a021400f80c7019602f4064899882c702140b189ef050e032c06480c7003e02f4326899994260d4c144c32713310a1e1cd8e9c82c72a8c0428273019200a48e1816282cb161c288855e82c70d6c4b6808500b20324063807b00e201f46b881651c6213441f38e35050e0a244ac83a5141a0e247898fb101ba00dc0b14e3580f601fc03e8fad03223c32718c08100f601f478b81911f69059603d807d1e2a06447d9416382c6059443b4d7180b2020403d807100fe01f48288f111f5e413c81b80dd006e058c0b284d107ce0a1c1448876953b19e420e84c291d7064478140859cb61934b00808527c223ac035839b1d6523ae9f98085abf2396c0428a9d1ae238c41cd88ea9c6301ec03f867b2bf923ae00b80290c9a092c475963d131d35fe37a8bf69ae30324063806b07492a7672d80c9005219348e195fe91d701ec03f828b9c6a0a2c71882a51c6d0a2e15382a91cf1021672d808100f601c403f807d0c9a5814afc8d7f11d62a8c5068a9d1ae24ff44f78e5f0712397474f8e3b1d823a947278287050a0a2407084d107ce06ec087828b017621dc23991c1010a05aa6b8c0c900fe01f41ba94970e5e581a54ece5b15461c5c50680c900fe00a403e864d153a09846b88ea113de0de41ba89cf0da61cbc30a8ebf84624d52750ce5f0712188c7464d7f9cb60324014864d0dea35fc2f995949aff460c06580c90d2135c66bf86231ae1397e03f807d1d423afc72f5607a3523952b02c07b00fe3a74109867b07020b52b00c0bd003e031c06580c9142657fe2f986f90c8d396eafc8e5aabfb0df416a55b38192031c10983a4a9231b3ca4854978c8a01fc03e8379292e56caafcc0bd002e449275cc18f03d93a7603f807d1ced396e72d8e9d1d353ace03f807d06fa0dd274ec07f00fa193449195f912b239de1bd83749cb71934afe89231546020403f8e9d1d66396c3368ebc9cb757f40408eb300fa396c32689230e8a39dc75c8a6eabfb0d441cd89589d3719745484e77810201f4afe85729c6b38d473b82ab1d3557f606580bd0056005c2bc857b0a1210942324ebf86ba3afaafbc08100f625cc5378473144214048984a9b8cf22a6a19dc031005e0ceaaf8c6790c253cfe38b86e10a2211ccacc88a10ce1258e79f89631e7153a616b82d929d2492a32fc65f16092c061c28b00abcf12042cd856eabc71c5cae14ed98dca3b62aeac4091e35574e8a883dcaba32d2427a8b1cab93572462f55cf8cb6195463f55c988123142adfc0e9149925de364872b005201fc00b807b22da4fdc109460792ee1af430355af8ada44b2abfc0e901ce37f2923d2470c8544fe11f913eaa7708fc69153d98dda4f64ab049e7990608ec5e6460b8942279c3054ed9858a09326c5c6bd067935b640e8858955f1b8cadf8159155e0d5c6d74aafab7e54ec6b685470a92056c0ac8ed91b16552c557806f0dc607f4ae883591c2a364422e844b2ac738345338e0aaa971b9468b823f18ad362e07c8d8b2ba53b66adf953b1ada151c2a4815b02b21b8c6bc8359155e573c6814d6d82b605640a786e50dc6552cabf956318be348c11f8ed91ada07e4ad795c9079a574c6be8d6f049a01541288031043e24ac21255d3a24a497c0278db69adb1ca43958d6d035d56be3718c5f0dca348c11f8d8b06ae35e26c5c06f24be362c6e0845d089636ec5338db89db31b8c1ac8d9b1b5e3b646bc557f8dca1b8cae795d106b2147c6d78d7918be348c92f95aeaa9755fcaa555d18dc6573c1ac95c8ab9f07f494f8d6d80de35b2ae4ce151c12115c6bc55bf8dc62cdcadf8ada960352d458055bfab7e08fca9d8980ab7f1b9459855bd8e6e2d12927d24f0cb156ee0fe85daaaff1b8c2a3812b024e2dda557caaf2afe151c5c7812518a556c62d58508ab5b207440955ab89561092ad0c4b3261939c60718659092a39c2acfc1c12125567607f82d8ab1303a4917557f8dc631ac3718d0b025e2e92ab5cbad025e3472ab1c6e30a8a04ac63e555b95ce090c5a7554f8dc60d54704554b8dc6317c59581251735) (ReplayFast.packedGroup 6 0x1fac4658769084e4e7c34d83870e82193432d914d068e320412b9436a9070c6461f4f87a40a14d43a69041190a543c46187eb109e2b94299cc69070e1bb437d813923ca0d1c8c386bf066614cc616862b07360d547c352059386271cb1f85db0bae13c49028c3f03ee2b94634939f073a43ba9cfd52b0e9a552c6448681229a520a902d63f0bae13c49cf963f0bae176c78389c3138e59049029565191148164e389c32c7e3c1c2ed85d72c821d1c37390412aea4534902564189c63feaabad63f2aea176a9cfd52b0e961d34aa58c890dce1a048a6939eac7f2b9462e858123fd58e62868c68a1ef19ec640872f0e5a1c844e189c71462154c74c8c850bb613c428384ff0c9e16742d1962521ee4eaca5a83d8a1ef19ec64086dd299a30fa7a2c0871dbf43dc15b45f98bf20a823e5c0770f952d6e7a28b5b1dbd58de07f8208ac630cec1fb47b38cae1ecab11cfdd1ea205447455621a06e0d748254c0d88e63034338561f8bca4e02b0ec18d12954cfe99f874aac131bb48fcc6db23f1581e1cd933f2bc958161c3874eac0308fc6c550d98eaa0dec86c55ff8e360ccc45c55fd915e2234219539fa73e1a6a7f7c043081e3fbc0454d8b8dc222fc38e888f0fd2362c30255f982562fd2afbc53d1f9d56be29b9070800b132c00255ab836a07b2acac1591d2956360ac929291df055c4774713865e1c4aa22c6f90b421a343a3518f883a5112328c6510dd2463a99fc75507ae0f5480887489d93139c99f4ec79d9212547634f8b9dca3e2a7a2c08316b63d141558f5ea56f0bfc95b52bf81864afa509ca132b1a049c0978ae2ab1b2c9c0928c5a9ecf0ae47b340b18a962164413881d0f7a10ac05c80b103d9556626b85af0a4610ac6b6854aaa971be43a55289a5121d2aa9dc4dd090d46ce0ac8e9523664a4aa90c10b06694e6e269939aa79b03549e654c980a206b2a5dc8bd0d6a180aa4bc59f1b4d3e763618f9ca733010c06f818f273205aaa48c36d291151fe38d95c2a7fb13d434d53f38dbe22f44a588532c114f1e3709116a7771b3c5fb53b7873655ea9c0c4090c0543f635a90fca6ef0e140d4533f87de123a83cd07906e14c86093812b16dd4b4e92d8b91024a315292dc12702562db22a4d47f24b6151c2a48d02a50f020403283012ab149c626e84a90915499604084e7276d496ea3f925b1a6d498e2809122a4b751fc2a28d0aa4473dfc0a68eb4a43b071c823521b8e620f5a8c0d18116922cac29b8b36a3cf074c669518ba642053c0ad8e4ca3034604ac68b22a303150ca5d517b961e2c542a18b1ca2d71d6c1c1933ea29b19546425113855a49e419e50df8cf61862863c38502ee0ddc15f81a4a1230c648c550718a1a102429050438cfa002a81fc7190dbe58da65fc67d197d400e26681c50f053fee18193ba9e4303ac7904fd587060f627e6c72322d53f2e0e8925a9f9312a49ac801d2a853ed607692d29f67014c8634fb18b963c3a7cec67d20250b4e17b82d29edb4684130404f809e44927b3c04d24453a6e1788e9a9e430b8c3c34f1989964a1a789c1b71e253c560dc93c69e270ea40f84f0182063c02787c4e72b5d05be0b78f0d8aae123a781c6351ae93c0617b91e69db70394760c15d00d93aee174903e9d430bdc3484e9f845a0a822ccc5230b321d8a74dc2b906453a2607f92669cf713241f1847c91d30f8c4744d3b822634ea73cc06101f6036273ac1b705c21e0a731c07705ce1e1a730c4e72991128e2518ffa9cbf15b48a74e5d86fe51da71bc385012206ba653c717194d2d6e5ad82a9054a3b825adcedb054e3d1a528cccb170a04bc6204a4994922942552caa51c6e2d6c0958b569c6f04940938bbe954b2b14552812f1579369e2be8da6994f1c6438d8ca69b2b36f46ca8e371b71396e1f093809c9f1b949314e438aaa383a71dce2b1c3e18ac6ef4e378a522aba71ac055084938ce06e921a9c631b8c1ac8d909c5f1b8ca904df580a61b941f795aa9ae31b9400d926495472abc3718d71154614dc29e8c5e954735c43718aa32a9535c637286e31ae2552c29c823f1ab535c637286e30a6e14f4a9d4cd989da10da618cc310c42188c7104c319bc6187c6ea4aa38a7231f2548c6e306b235e252dc0110855291e136902920b209ac75d426d948e09cc1368e7a948f401413c8e8a94272adc5cb812b16e528365068a131c6e09c47194a1384e609ec7874a0d9e423c6472149ef953e33622dec5bd208639ca4f5c9eb1faa09cc73049eb84f209b473149bd822e060a4ccce2f13d626644de8e2f13d6266473c49eb9c5e09dc13c826d1d1126f61388e7491e71bac4de451b89ea16fa109c08100fe01f41ba83790e621b542ba40cba1d245ec87340858b024a0a00fc661003e084c042808100fa291c28d80cb11e629bc2bd857291e7007c52389eb003e23cc74d49eb803e2a8c38b8213150a1b7c2788a5b0a6e25b62c4916281972a8c065802b086e288438b8a85019602f4040807d0a1213d44b68a6f0aee15cc52d850b0e5a14dc9a984010812285c548496d810211cc86f858914b5146e04280cb0056146c21b455d88e630c42ae48f3810201ec20e84bc8a37007c5518a470426146c2c38717150a1b7ca868a5b144214dc4d9451b803e3a6a063c02b004e146a00fc085019600ac21b801f00f600ac00b807d0c9a)))) (q (q (ReplayFast.packedGroup 6 0x1acc3ff838b05060d7a4e2c9c31012322412b8c7b18ba150ca7249c193862024644825718f631742a189c1138a1e143bd8c4f1902539476fcbfd190a2024644825718f631742a1851b2a49320629988091912095c63d8c5d0a861b6c639d5011901313e4048c8904ae31ec62e8543068a30fc627948e98d3270c4048c8904ae31eca948c5c989f0d1461f825718f6078c5ba8bfd190a270c4048c8918ba150c36d84f5189e54346408edf29e61c0a5fec25718f620246448c5d0a86270c81288c50a66566a572c30d0d121a72299c8091912270c35b825718f631742a186ad296e1bf446688832c4a2b9428d8c4f118a1fd429084010b7e13c4888853295cb0d1461f825718f6076c0f1890f16e9270e404946a929f1794ad7864f2a264e02404c75104ae31ec4048c4f09ea317436f825718f6202462789c3068a30fc5728c6903ce16fc43e87f52b5e3204093866916ea2174b1294b7277618c2404cc5d2402253c5328bcb04ae1b8c3d794b719021b7440488bf2b4e3212532c6e3050d1ebe3d7800a929f480412b8c7b068a30fca8394b70cd2317436f8ae503ce276a3d7c67d22190d16634825718f61d541a28c890dc61bd44e187af0d6e5894a5b95e50b0e2b945329169189e214c2bd887f209246748218b748f5f31743d78c4f14ca161c572959b129d2996572825718f613d44e185b510fe214c63491690a1a31724e1cc6904ae31ec29f8ae48f5f0d146448c6915ca1ebc2c38c5d17fa20243778c848f5f0d1464487af15ca5594a3d894f2ade270a4a7c34519121bd4af28c2d2a561fb49f947af868a322463987af16ea0e0c2c193650cf2270c4288ae504ae31ecaf68c688f5f1ebc616825718f631a4639858902ce520a3d7c25718f631a463985890a220d1464486f50eaa4edc1cd95e50b522b9406981d30a7e45a44a7885316ea21fc8ce434598d2095c63d853d0dd656ec1a28f09296e299412b8c7b09ea19843d74f098daa1b34af2856b22a5299662791ff26811ebe12b8c7b18d214f437586fd119a220c2da858711961da446286db0eaa4ff43408a6488c317942f691ba868b095c3d7846118d21bac12b8c7b0a7a1b6c3aa8345189e13d433086fd118a233444185b50b0e29963a6839b27d630b21a2cc690dd6095c63d853d23fe3e1c46288cd0fea21944418c5d288210041a28c732cf2439490c916103b611b40b0818d09e24c4496f8b74868b15ec12b8c7b18d214f43758f87118a118462e850d1186213c3fb83450b0e45a457243458eaa1d341c3839b0ae20d1461644618d0231a412b8c7b0a7a1bec5328f09098e1a3427684e3190a453481288c511961fd4432876927fa3174a20804708021184a1596458bfa19aaa15cc4f18d2095c63d8c81285655bc8728c7294cb31a4375825718f614f41ce868f05ee0bf4642914d204a211462e8a65296e51fe36d88bc94cb1d541bd8a0114ca0f62784c6811e121a429f9cc69070e5952784c6f918d21bac12b8c7b0a7a1d54a3f8c2d0cc257941cd93a10b0e4fcc78454b18eaa0deca58563f83f20f7299fc755267d10a63788428a9f31b6c42e53f383b647ce8f98fce9013202457252698dee53e4a1b92691ca9202663493f30b0e54ac1c386670dee1b7c4048c3f2bca52dc6168333230e561e3f788bc90131b7c40453f38a1a095c63d854527e63204a868c4f09ea599a9f9c50d04ae31ec2a2865d22d221444299587269e21fc62784010b6a13c49f94809aa560e1c12b8c7b03ce276c1d686b910121fbc8c3556f8af619e4a86841d0d2213ecab75525aa1a313a9f9c25718f61514428885310fe46745ba9111296e549276fcc8104ae13c4200818b1c5a44448758bcb296e08ec1888edea22338b40054fed88d60fb423449938cce264a7c3d50f0dfa3e1c6424bfd8a1a095c63d853f27e5271e0f385450b71270ea928c8084af4804b1f8c890dea095c32689e284af2ff4b2282570e5e444212bd645138630fc7f68c2d04ae1674639962517fa16044e38bcb2c9206aab22c2570b3a31cc2c38161290740fc62e4fedac7e3224371858106fe4a0c4e38fed0cfe270c37a875721ef19a45fb4fed8cf2520a4e3d63f19121b8c2c0928317fa43da4e1c2570b42168c4e189c72c7e322437a86e30b020e0c9418de501b22b94b228bfd160e2f2c188929f00de03dc07a917525463fb474c4bfdac7e322437a81fd2c7e32243ab8bfd04ad59561999186a2231604b1f8c890eae1b8c39991112caa31cc1c18c3f06fe30b4a5b8bcb034a59260419648acab167412b564984ae161cb248c5ca2231604b1f8c890eae1b8c888564f870616040fe81a8ac9712bca2e56498dbe40fca36835d274959167fb8256a6db1d6c2c0838326da45aab21c57f250558fe12b859d2b7731a437596251cf94e869d086fea2f316048bc55758a1e55f42af5483845e320212bc75304ad51ae3308c88a73f100450b52058b0256ea8ffd14d1f0f196ca868c809e130c1418883d907022f2a219c5e508652a1e3728a8684af58fc12b453396ea049c5724257a40a095c2a98c8884af31a412b84f10bba481429a8ae50cc251ac78488c30d021fac427874d208214cc6424f0998ba51ac46587690d3a520c0fe91fe84af31a4902853515ca43a4461884f0272095c7848c5c84af48147c3868115ca04e429a90e91186) (q (ReplayFast.packedGroup 6 0x1b43ba87bf11ca019c031852f0172135c0f68f7b06860eb24ffc0e501ce487a297c06d0eea1dcc3df93c3075a0fae0dc81ec871f019c03180611c9a14b475840578a6a3f3c467880f1186213c37588e50b560194030852f0a62015c1d683ab036a03ac0f687bd0f721dcc0368d7b1d1626fc20383eb2791015e47285ab00ca018402b81c106863a2ca8285cb0b8e0e3c7ee905301ca132c8dc49cb8b5624f448d806300c21bac29c8f811d6e272c0da80e5244207b24e5c06500c2487c1828a5c933f26544cf89ff0256272a4ffc0630256269409c8d9d11e5267e032806300c227fc4cf918b0a6a288c4df81391c9a09ac7a849ff932a290a4fdc5470a82288a10ac21500ce01947f983430a52415210ac063042a3ddc29490a4842b019c0328063042926568e889838aa6008210acff31f11034606880cf017e019403080150046260c50482151245260e4fd8a0301a2033c05f806500c20c9c4c18c15118a08c43f09561132927ee4fd80d1019e02fc0328061064e27ba4fdc0cf017e00540118665064e0944068806500c230524fcc6830d35034606896408bd701940308ed481a327e406882c30aa62a5c4ff8a311406033c05f83270bd616744fd87190a22265451ac5e50dba266cab988888bd70b0c2a98a9700ca018400a802304a228d48108e8504de403a068c0cf207228242c3956501a21a4481c8a0914620082230c5eb08c1590681c8a08ac731794327860297af07e45eb51858dae0dbc8c2560786f60e6cb0696068c834eac99f45138da61b3c36a86470a261902b12c2fb2401579e7fb95dda3ca54aaaddc41d2be1457e3d9915f0d39568e33495dd0cd21c3c3658616a97352e434d55a18a862efa9afc49511653c6e78d935f0565534ea3b85830e5e1312776c07d29a50a261448193031a3bb2accd5991e4e03bc78f559981c2038c844558b8fba0abaabcd515074955be24c804307c23c64ad684109df301cc03c8ef886f30de43f9553d89b210c2a94c37d06e154962488488aa1f19b473d520b8992125427c920b011947361f091cca30315248c050958a52149c84a51cd80be13648e655018a3e5562209c51f008e104a7c8c75328c93e2e36b8ee78a32145c0194ee59dca3e2c77384991f21498e33e9262a9e70fbc20e8488a9cb13d435286a10c9a1a04a2595650a6a161c9f154e18bc207342eb455d8bd21a0c2ae51f18ea6522c2ed91f10bad47d637491f4a0f301441284379a0f20de20c0c4e90911046e0c0851902354c268a6930925e1507e03f941ea3ab01d48ea54d18cd6111c8e849bd83a20dac4de54b9892619c288ad1150df9523e1cd948786f60dc2996d50f265a589aa41c05b00ba3d72a3ad0d512f64162a35c74920221d2a948d291034951160d281af0afa4272948d42f03112ed603b82dd0f0d2e163aa839b1fa92b9636786d30c851a7e1c28ba5173614345bb837d16fe0cbc38d86e112ce25ac1c08b850d3e2ed4377871d117e441440787e90ed217ac2f683192602195c11e869d278e1a940768ae5099e0e34948469f870a0df45bf871b16ee1a7ca058bb08d3f0df41c28b7f0e362ddc397869f263950ae11f865d0e2550362749422a8171974b0051938712464c98753f38dba521a9e2c1d3030d4eee18c95a2a6c713d435252d38bc64b4a4c1c6e913054c763328e54a32f21f440381e7263a465a9a0c5f321bd4c764b485b8a617038c98552d38802437a81cc6fb06a5083e108820f207148b69698b21025e2b72175d22d05d62b4a985c49509922382783cf070402176a96fd2df2a7a049c0928c5ea5bf2cac55d812f15cd4b461c48360a593196c4c04f41a9d63d0267ec32f047e33f28fbc54723ed490e22d84c4a40b1cc439783fd0c310bae1758b7b02562aa2175c12f024a2bb2173c2eb05ce40da900c6cf0d921b5474f51ff822605024e1c1b3138547c6080964091df06cc47751ef8706562a8f3c07729a147260e692d0991300b4644519d87064c2a53bc67914ed08be2fe822e98f7034c63d519984de4f124fec4d113f939ee2498e7aa2c31d6c9024f9d8afe3e728a6c4cb255d444615f9198a21b040c96150438af2579a812c0dd25911e3e0a7878e8ec7148c3b145ff831a17fa627c57f189d3fd63ab94b89f0f1d4ca224edf80e63fd20c4c1cf03113ae607b95a09cdf0e84a0546a78e321a9a72cc37f248533561c0931c8a4b1c5c2924ccd8dee5382644c0191cb1321638b8cd499031b84acc4c7b873a59ba639c14f1cdd31a61bd8ccc98bb169cabc4c4f8eb64d8a61fd1f1212530b61268251043e514a5fec0f326192f2e36d86e118e92dd60799474938b15b48f349c381be3ae24e0c1bb23910f0e15391ee876f0edc1e1873290130bf499b46b38afe19e4280841d09751a8e17f826489ef1c6c91d43458812150ca06425789ee1a8c12b86b31381095e12b8c7b068a30fc0ee8c81138a3b7a351c9c31012322412b8c7b18ba150c1a28c3f09e627145f48c6911961da435144f79012322412b8c7b18ba150c1a28c3f09ee07a44e285be8d6714cc4048c8904ae31ec62e85430db631cc1a28c3f04ae31ec62e89c51dbe078c5ba86b32c722024644825718f631742a189c317fa321438188c50fea19ec9cf85208d6714cc4e188091912095c63d8c5d0a861b6c1a28c3f1796002c9a0871d185a) (ReplayFast.packedGroup 6 0x496684e87f30b46522a8b5c35722d502fe05f81aca4af1d2cb058748a4970d5c1ee4b078b42168c1ce8b06a43f162440251f3aac208c48f94a7f850a1a0cb13951f14fd483e37a90cd2ac947ce84d9567133d47c688182550e9d27ae1c289ea9f973f349448fcb0e95475e93682d0a397419449780d901ee4c0a8d7c09f097946261cd87552bca59b43a449bb9e1226ea884c6cf291d177e2ef8185067257a2206d161081a168c7a148fd8b3a23f2206c5810819005600a941e9ddb00547764641802a19027c5c0151f1543be00a9606a19b00548f850a5802a51aa84ac01526d941c600a933ea0db00549325065802a4a12822c01523953ece00a8fb293d300544f44f01802a3c027fdc0151ff52c0600a8b0093cb00544f25039802a4b8a810c01529090a5e00a8296a0230054a5a500f802a4eaa804c01528053ff600a9438928700544a14ff3802a404272cc0151cb1306600a8c18960f00545834cb9802a32e27edc0152c053f6600a96109537005454d4927802a249a52bc01514ad3f3e00a924a9f1300549dc4f81802a4e427bdc01527513de600a93bc9eef005498b492f802a24ba7b9c01524ad3d3e00a92b29e93005495a4f43802a496206cc01501b13c6e00a90ee806700540194ee7913e225a771c1e3260120de45e91712ac208c44cf909b060a20da76ac58923e53b1e0f1955c881b00543a9840c8627167454083130ae53aa6994891a9d030e2474049898bca1bbc4c44e918bce46bc8034e8186325472739d2ef0ae51c2e00a89791e021c2a71ec31929c934ee33e91489a630a143fc4a43802a027484d8e2d17de250c0d64a278d025812511c0150df23e1c97146b18cfa54ba301c409269e21f445693e32ce24ff21a2c409068a1abc35894130c05283e00a8c4f12f245ac27e93aa85f70a8499282fb0e9128261c2809d17de06b4236940880cb161c03249fb8cba4ffa4d2c9a5200d27ae33e809d05ad275e3b48a270d392696ac58892932b1a04192498388e63c6a4adc015267e0e7c32094b52c7d254e27a90c0927b020c0d2493583b62012496c37f1d9924a600a859d12e647c448d491d864237ca48dc59d270924569c0951320e123f6af286cd0af226ea472d5fd27f922d645a93fc8d7b16743a985da86bf0054a53933d052a3b9a161c6f92a961d1c1c3868106be1af433940bfa4d606ba033c6792245019638c910880c70db40c340618a5a4c2202bc0ff2995008e69d814280433b1c71e40158042005405f806500c6018402b88fd123628c47408067004614a47a18e49047e09e449486691eb9008e05f8057004228c47408023002a01940308e93289e403413c866920d9019e00a80bf00ce019403090091d1e08fc13c89290cd2419202bc8e5004602fc02b9449122a14ec33382c2922b008405f8a312311015e02b80230042018c030907703fa275a472c02300ae02fc3ac870f0dee0b0c472812b13492396011801500ca018429d89151331008e4c180be802b008405f80150046092c12888e513ad245602b806300c2462c1e690768ecb0d5c385c75b0706475a325d3e327fa17ae2c386812a290e3e37693a0869309bc7ae434184d235ca10acdb104de36ca067c33304b60e4c1a440bf80420d5c10a8341019e019403180610bd602fc09c8f5104e63932067c5cb1d2102fe02b80cf017e019403180610bd604e47a88e4d1f0a09bc135845908a63d947a489791efe3de419182c524c63b8c24c838e8bd7288c02b806300c2049c8ba81fd12b50fe67a8814d1d150d0610a893d0dda14d4af18934842b1c2c2f593e711861bb436d806700ca018c48d891507f214347088f8120aa42e41a082151d0214b43b290cd0bc6192a385c93d0bd7018c030918a87f327ec48d853912290b0e7fe8a2300ca018c09c94491eb103362c3916880af015c066920f05850e3e507812712a50b0e1fc82c300c20e3c7418a091fb63aa21c7c5eb04de3f6c1c745eb858651822ded4791c910b0e2de83f90586033c03180612892056c90685eb04d251622f5c06300c2515a1fcc023002a0fe412845bd85860564521438f858601941c78155203e09ac822438f80ca018c7a3831f84d63d3a066c023002a03340328061017e033c18f899481a327ac7ec8e7304d63f8a066c06500c2033c05f83270586015c068806306320e3c1ac80cd254616f2066c0cd017e08244728200871f019403080cf017e0c9ca1a899885870e3c2f583870586247438589e285875524161470b80ae0fe41c785eb070e24a4068864d0e16199c49683190bca1d24340869d115a222c4cd88fc8bd700841c7891b01a2019c0328063146217ac7ed83191d0234c248ec6f5071d17ae1c785531236034403380631fb60c6448e85eb212a3dca48ec0d106320fe449486dd0b3a57bc48e43f98042015c1fc8a9706b10fe61fc80569d6f1a0c53f4e85899610aa4ffc65513fd36762ab848694bb155c0b54a4380c601840ad814f1c892826032806104ea09a474949ff8dd227fa501c68304ad27fe34193a0939714f48f9499f870a027433e82d8932b092c4cc48e5870a19ec60840ad815a01b2297c7532cc90e3e1a98057933e245402b899f11f9015e4cf899501a200840918131025e019403185ab139614d449e891b0dd63f3c28688cf101e015c2c3838f13fe14bca828f508a5f))) (q (ReplayFast.packedGroup 6 0x275a7c5c01d006202047c5848aa8a31b74a9c5373886e118a9a5c7190e3632a2652c7190e3632929a1d42f08c54bf6286966aa5a73a7c1674611851218427ebcfd704d64dca7a0c1571e81496612e8ab6826f042409b9092a46713b4a8a50bfa9d6395a475d00f25f90a26144826b11d53a5e72b83431d2d055682a81551ea1187e30f86210c4642fa30fd04f0c3e416a85ad0cb216a126479551b784ba23aa12fc25f238a0f62741d45128d23a0c137901ea14f12f42c242a9a00a3c4415490369f07429c7c1834320ad44de06180d30405332615c94fe97f348cc1014beb81ca07c25f4c4e10bb50c4e2bc83128d4b44dc3524be5820214225c7d0bf20b6188c86a4b1b8afa2a1a585c02f03052b3e180874895731bb483a4a93918a211444594ba8d7b15e435e4a1589ea4ff428d93e30d4a2fa417181b9236d28265049472940b01fc03d82d6927308c49ec4933803a123a3e7c75324b10ace99a82b3263e0ba49a147cd8712231a3e5cd7508c5120e2ce9516880f249c86f40cbab6e120c06543ab8e2e47e218bc409130509660928b8e82d319ec04240cf8e2e5822065cbeb0cc21bb437e88c50fc205a406595ef159d032e5f581691616032c55c8b29025e095a065c2a31266198437686fd119e203c46187eb118a21943fb818b080e2be4199838925a22814a6e80cb019e0d2c1d58a1504b20a04146810f060a0c5c3e687cf12561f2c3cd91c10f7e2c6c09f816b03da11bc872440784ae2ca41c289390cc21bb437e88cd110623143f095612bd62f9411886e50cf602145a3934b167e1c642878a9325a6101a0b4cbeb240605a433086ed0dfa23143f08beb04ae49345fc416997d6095c1c28cc90cc21bb437e88cf101e233444188c50fc22fac8f9812b2c061b9433d808502d1580e33086ed0dfa23143f0812b17d657ac69055efa49a095a664cbeb04ae04ac66455eb847e5582adfc45f088e114c75190852b7e420aaf4cb4509ea2c625ecc31117b1574e4cf805713d556de38b9018aaa7339c27a8d16aa0b097461e54e78d9a522aa62c5e92bfd4afe38b9612977708fc11d8bba82d32ca467581691a352fe6567812b17f12f965f28d20a4cb4afc7bb41df83be53120b8c145028e044c0b8417d92e65412013c02702f9167e2bc859ea1fb1b84a734ee9873649921afcee906bd0d162a1834497af0e045eb43c381ba0f0a356c6ad21f94ac607692b0a9af03b4a6b400581ca001254dd44f153545e63ad917880c7074403145338e2e14ca8e4c101239132260178c88a89f17d4a274ef980ea3be2a90c3692c494fbe38b93eea9771b74a5d4e6f81a639ba438c1bf10e1465601c9194a4d3198c93450c78672431a7dac15b2a4139d60758e749a8306e47da459989ae16622a0c5411a814ac626592b0a9af06e4a6b433582b60cd21edc71b07b50a5eb068296a98b53145b74b9d973a150caa9558ba302433aab9c09328ed3dee1d183a11ef5559e138908aaa93497cae955418eaa54d61cd928494131004504534b8afa243c9a581db012e16e42c3835eaa271c8439282d0aa0b1674832cf870ea6545c347906486530b1419454cb92f211348b049298df224a2a5ac7550736552aa53c58720714bf697e83d89f2313fc283900f1446168c7c88f1aa7cb1384271957895cb1b54367941d15c93e7e2a195b682fb0df40178019052e3f64149817d01b1144e364851291d74f944758f9ea7eb0ccc9fa4baf9a4204bc5d749018a1e240208dc3390235167e0fb859e99631c6c38b8cb08bbf074c2ef548581ee5552a40c6e50cf2590a92cd25902ea16749445479a2f2337494f546b81a657aa5e8c71b0e2e2f42a30c385150d516666c92ab0e8d513e20d95f0a89340440ff838107b150e602881aea2cf16043ad9166a86b19ec809542f8186035c28443bf876a0efa2cfc59f0bb9325e00f864d124e27943094c93992614f464b541f887e384ca1b4b9d973a2e4aa09cd7509794cfe99f95351a091506a098d070a822c9aa09c5470a722cca91dc5790e6525a638d894b12d248ea67cce4119f1502600c80a2995b1c6c656540383e60e0c2be817503514f260188298a7870e0ca1753bd9042398a9dcc40128814eae168907905a94ea69d48ad90a82314a9d4c5390a8e2b6a9c8c4350c894e160ec80d8a6db13bc17b80d8925315e4494533f8a8214e459250cd8ea64332994c59b0ade410c4bc84852a854c5e2778b00a6131a3c34680d89c233844aa04cad8e2e32b297bc357219d290e2c18a42a5c7052ca4052b58afe17820d5c385013a160c0d552b38eb607f47ea509583fa26e484a91609413160c5045109a7d6231214fc22d053d0ffe1ff949c9dab14f476a4195832a158a7a1c39b1d3a483c2d186f50eaa0dec1cd8e6f01b207fc74c875506f60f640818f431f9e44247375285a6561d22936c889112a533a935c6f921dd43368668746a1831d340e583a4a17b42f479590d321963e1403090b4a15b031406a8200970b2e141cd8e9d215a46340b99010a15f07e40f9912d002a05ec73b50ad87360b241608b85032e39da852c75503f207cc1de957b28ca0362793d2f707ad3c9634b8ebc9e471d541e090a49c833c9c71fce3f092a124c7914e3fa15a126479240218042390424984991c7d3c9e79390c1092e42ba932d5b3201d498e2d186910e99) (q (ReplayFast.packedGroup 6 0x48e24bbc661068a15f4356839b073a14bc1c18755280a1c2c37c90410b4a403c8ce8bd701221c9ca4492d28e171ab435186fb0a4219ac1ab92e88d5b1bec33083450eaa33cc3568681071f0c141c746ad8a42198437d8755068a33cc297831b0d5a5824b48865f10151ab63aa87490d9a1d342be85a70b4a4b1c580452f8a4219841a286ad0a5e2d7c1c187550df633cc9f092451d421be4549452f8d5a148433083450eaa1beca01867f171625dc5d787450e1614ba5d7c7550cfe2e2c4bb86c307061bec549c35720e11c2e1ab870a8d5b148433083450df61ab433f8a9316bf0e6c3308b5b8dda323a549c3830eaa33cc3a49235248a1b0c04294068d5b148433083450eaa1bec33f8b8b0d86246c297c3572302390a24fd5572a290d16356852f093e2c145ad86ad0a5e127c37686db0dfe2314b4686db118a2d7c1a28c4908122a4a5adc6ad0a5e127c32f86ad0a5e127c5ad825696fb06c42d44b5b87360e043aa86ed27ce55dc9d688c51d1e227c37c9649296a1d2427786812742533c182828107b25a14167449f8a420e0424f80cf175d127e3aa86db18ee312c27a86ed27ce32dc46288cb119a0c149f58769110630a49fe839b21b21a041ec8c650a7a127a297cb5b0cbe14bca5b960896bf4fac60f452f8a5e1ab25adc5210d5a2d7c29786ed0dfe231436d93eb16b514be37d8b7d060a14bc340838e8a5f0e6c74e87550a5e1d3493185a120212d7e36d8c4b27ce231443293eb185223f46328c6f0a22583c23982568d5b2d7c81a865f21fa1ab41cd837b0eaa2f145de86ed27ce13d446588cd196e1da4441830527fa43641ec86812b42127a81ad109206a2d7c87ed0fd0d5b08ec35651098cbe2d7a87ec6db177244249f350358df640d25afc52121fa1bb45af4f4586223d125afd20b2d0e2d7a905cbc7189631dc1889688a1fb148437d9035195b32b480c503586f60e6c47e8c6916fa48d40c2802d003200bcaf9829696fb0d5c86c4b5b96fa04bc64c46af937216049948b5a8d5b1ab435791f89d1f31342048c5a9a8f0c4415b4b5f97ea2f1c0978b5e99e70e0c1ab83d497d30c0c1ec4bd18676505a5d5c01b04c52e2e1c18ecc96370e1458d4b8981c6482a5b0cbe90bc12a6638d87171939259628690fc908b1c5c901464b92aa39a473f45478c32115c30a4543a8124a7a210c42108323962290ca990dda2d8442280cb12ca19ec37291670a42150c2a3931d1d1d14864b2867b108a032c54c86ed0cc21b9437e88cb119a1da444191670a42437c3658e7d1a8e192c679452195321bb42908b61aa3639f2290c4010cc21bb437e88c50fea148435b8e7c96b30e140d282bb07b12a664b2867b108a1b942be914901952596b4986ed20ea25945e8901892cb211400580cb0df60ad2461d57d2c35211606586610db61bb437f88c5108a230c4b288bd27d61c5ca8d88fd19392596b4986610dda1bfc46287e1025e032c461875b108a0cb437286db2ad256dc5b083810cf648eca968ba69187198437686ff119a220c4658769118a032c36d88c327d647e438b9663193a346c3aa839b196e1a6c1bd83050d020f643a681db2069230eb4986610dda1bfc46287e1025e232c44d832d11862e2cab487b316b25a545c448c3ad26198437686ff025e0cb446187eb1532233444188cb0ed2211406583a70db6571c5d589652d1d5a5633d931cad271984b48c6ed0a6647e2b47c54302562852b46d3eb18414afe95f8256ad1719948ab56898dda1bfc465876926c55a1e37f88c50fc255a435c91f8ad0b54cc7bb56838b460362b40c75b247530fe2bc85708f43070c61f415f8f42057ab3fccb909894686ad491a0acfb01bc22e84bca487115492145fb805200ac2fd52438e621cbc0379242acf701bc8a882d4a17b2d042398b1c9d8b138c270874c9d2f3a5c7624e8f968e55dc5a24e6992aa39a47474a3f947e42f2b1fc3192c7d4e463469390a4db49b480356759956327c29b8ca29abf195c6af567185e63f52b37c65d1a451b0637986c0accb21f4456864a8653014419456639a3613d4675530f90ba1fb4987565f845a0beab24c755073a5192a0ac3332829553667b954d19d959062398ee6ac7f0c445f056258cba32ba606c5e902ce3032773c9311dce1ecaabbd3e72aee1ecab08c50d0a6e59aab05c31b079a3c6c2f05511aa9a33da360c6c12bd9337ea888d1a994b350c6b085371a51127e3aa81db077a127c2dc4c959ab62ec40f18cde991f1bfc8fc88c50e321ad438d8ca5111632549c08c8eac0f2eb45cd8537174958161cf8182a4c71d5406980d5073e498ab01c3331f1922d645a851aabdf17a434188b6abc31c6438d8af0ab171a0c9f755399a1634541728d1caa4f578445e52e5a5ca1d32a7fc01b013d1f8e3f18feca9d751ec34852058e5e481430c807d13c939460ab8e50959f09847538acea9bb0e245e954bb8e361c5c6594255a20609543a4549783961d2a8f2d1e51fee1d2aa49c18703a2074c3a552a387122bea6d3c5a71b4d39969518e65029a3cdaa2fc3f128bd51462aa958aa34721e446a46af8d5e5142650c9f92346524a649c5e50c591f2e3e584ba8a73324c29c8543194151a642e871d100e1ffca934ee5810e27ca5add49701b10086010814d1dc90a2e5ad814d051542fe9d28b0c9e833d0485f49d78c9e) (ReplayFast.packedGroup 6 0x136426a904f20a250442b68c192295556e081903b05c603f4745805901ee3c4401b807302023f7406d8439209e136422690551db61dbc3c181b51ea203040a355579f5e550e9bf8f50aa6f3f740ab8e8aaa5b1b7446a54ef8f72039c2d99470a84f1b8c3a887aea4ff1b9493f43ff862208ec1ff49a5862208ec32e89a4a21f1d64334910ea67706b4140933aa40319a49464cd586ae33528fac68315353b3e2f4958a97df4b7c50991f524052a767ed920082f305e484d4a9b819633841c48cb282f319ec0bc86e5070a02120bcd4ef013a160c1c28a9d284e2fbc767848f2a5a54dc54d8179035954de71694ef0c1e574aa96d4ef0b062a748e48ac72a593b3ea77867b08363b3c10480d3148554b65ce95d2a9df160c3728d3a97df10745f754eb83b6426a71bc3870e961d242c38681100a0ea43504d278e461c841c280912b3a38da643ce9b19e52d4e6438d2702562d4aa74c5111901351e92682390fca1f646a354e38dc222f2a6dc1db2ab9536607291b8a97f451c06792de94d718dc535431f863e3a0a907cc5104722fb27cfc553241d1b1e2ce867d0afe1d4c363872b0d8615c448d874b03a20c0c7cf8c19012a52fc9d380ff05a9533e2b68a58a70b13849c254838aa63fd428087e2a8f32b843278ae2a89314ec29b8adea5a71b74969519da33a320a61ecc3d15c6079c63c543f83be276a2dfc1e10b7d4aee03b92baa8732794af852d79e0213bc2ee529da4c62f3293cc24d13ce3702934d4390495279e4f3929d1835279e11f89e6a23f0e0c372875524fd43ce38e958523f1438637a93b70ea21b8c33d82fd20ef482481ec43b24d10bf61cd837b0cf61d24af292851d42030c17e83d905aa20b488d427d8cae0c4412e827d2499409e1878d529d4b1b849f54e8d8622354a3ebc66127b1123624687d69aa708e415792791aa52f7618c831117b92e761248247006527a65ce960684471b5c111811713d134be6978e8d04f609cc81e4e8d9d4a09c47464eb5a04e3ad41359052a067017c03c84d10f0d406e3be881710420f8478c84110c3a591261dcf190c9e10425ddcbbb187608e45ee4fd58eb23f52507ca0f142d3fa633191409fcf002c8704fe58a7a54da7efc23907b5275e34189d69edf19e4a6d4f6b84620f6a7b4c6e521e53d1e568828515f518be32985e50c5d3b8624c911f1e3139fe25e9311242a06a404f4e698992124c46b436b86d64e2a52dc797103a14b426b8a5b28a9392601e806d2b1203947ef4e47ab52088a560c145028e0064060912492ab0c4418c8ac0863f0c7c4aa8e4704d239a42948e489c8f39fc2948e4692ab255413a826f25ad39160e581cd2a5531ce83b815b18e605647224e4b9c963dac7b78ee114ce3da2782d4e32065392e0a98f0487ef0fdca2c431fa03614a47a3831f1c953c167f48f051fca299c7f34c3f8b96242c61f4bd986322f6291fc0d7247d505ea0b9542a83f58dc069920ca8130be417982cea807505c24350f38cf243ca9f3c2f52305406e734901a9e7b1a8c53a91829cdb39b40a68f3ca7bf136c26c90baa7bb556c56853db8e464f723c4c4ef0f114eb682784d720ad35663708d58a12b14d484a9180a47753acab24d2b9d4e34ac8c14cd5a4760f5a54dd28d0066092454d409b8cf6006c124809b19a94e6633d85f7048e18629b9c57b0d61487e38c921ea6df1b8c3a88286a6731c642c489b299431a0cb1948cb8dfa232c3b48ca0a6532174aef53178bd24fba989d3df2cad49fe2c1927e9edb0984ad48f6ca5a71b7c3708c58a58f322c1578ce089ef0c1427b4bb7976e04bc694526397f604bc5b1523ba4920f5291cc23f04762f0a916c23b047e2af290dc16718e945be011916f0285482e390872f07b9166e2cd84811ce5477638d871715f146763278c86a2f731f4a4d8c5ea2c31c8c90d51098dba4772281c0c50a064dca87ec07f00f60b52857c0fd098941ee14a94bca0871b241435035aae2095a7cfc57f258e410c06c4f438b060264a6c4cdf9f3e337a795c5a527b53a3e836936e999f1d541c1839b1086333caf293170e91385e27584ed0e992c1e2d2868d208126e64dc81fd0eb60e0c4bc8c4f144613f4475440d960e0c6c2064031806253ba67cc6fb23ee45ea583c9b922c22c1c95948cd919a220c4658769118a20c499c8a148a87593c2a187f296af093417640cf8cb6033a32fcb65050a2d5a067c0cf0cbe095a65bc02f0309323e12e8c7e977b0bb406549358b0e24d25d7c753287d10ce329843294870e14521459f8eb6167a5c2c4bd19f12d7e27790ae96b74edc7a1495b8702256a585c0bd28912a4e3968b8493131b744c44a0f88ae507a4bbc75b28f110364dc840c8e1726e450742eb83160baa356c18b245914be0d99398868b2c2caa142ed8cc20d1429786ad07360bb4385831d276225dc3468a9292ef1484356870b077625da385c6ad05da1d042978661068a0e0c3aa86fb280a1c2c346835712b52a4e1cd839f0706403c03e807b298253a24bbc6610df619ac70b960885db1ab4290866105da0e6c5ad42ed8d5a0e6c1cf852f0a4219841a283830eaa1bec2be8c89028625dc18e93b105da41042d2900f00fa4c4a176d3b107760a8c0c5866b0d4601aca418ff91c2a40a482c90d51f0a40445c582ed036a131c15e82c920f63cac03b804101be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136c08295370efa1e9c3de883d060a40943b78767209a05b427c89c309221254439cfaf101345cc828416d80e603f482984cb00be036c6e585ab2296155ca1e849520a215b47d7818f036607ac0b68783071654723b3c49928791d0609d80f101ea03cc745903b2a6e18ec826827b08a6416231dc0f5207603c474580fd20a6413c26580db018a030c526861d0d2e1a4482d413b81fa414c223905902763c4407a856b8d3240ea09dcdcd018a018c22390590876413407e905309321d0481d80ff1fba1d9c349905b02761cfcb3b413ba09a03f482984990106416403180db0182373431d8e6120a212f426484f90b56452c49185570ad619847d78cf127f214bc09d8f508ecf3f7404ac83b0ef650f2031c0fd20a6415c03185b10b5a3f7482a80ff207602548278741888e18ce07e90530d32416204ac0fd20a6415c27a80c10186031407e90530b623f747bb8f1101fe40ec04a82a305560a9c802903710121e2a04ac0c10186031407e90530b623f747bb8f1101f23a2c01b805901fe40ec2d69055099a036c459877d1042466418588e10b224534047c4532099018e07e905320ae018c82780951e22023c7ee80f901fe3a2c81d80370c664144ace8307171118ce07c8e8b01fe40ec3b380fd20a6133406d863309f220ec60a877b11660a8c153957c8c6703f482980c5092212643a0408f80e6017c07e9053099a036c062808f1a8220e427c8491092a12643a09050811f1d9c07e9053099a21d474580fb20760b8416e904b206e18cc41e883b104220a43bd808f20a20f9c24a8659273611ec2968faf0aae3d441b68188811f03f482980db018621cc9549005043e4cdc99282a306da49b4047487389221264439463381fa414c06d80c51b9a13e434c8491092a4164319905090eb1d9c07e9053099a036c26d883d09f2124424a849920a221ce82683ef03011d9e07e9053099a036c82d8767207603fc07d8fdd1d1621cc828849509f2136c41e4873a0b61d9c81d80fb01fe017c43a8767207603fc7ee81b901f63a2c07e9053099a036c06286891dc2413426d883d10e613e42cb84910aae508a26dc77309b521d67ee807301fa414c6a0876f18311d9e07e869720a50256031904f20ae03f482980f5207602543b3878b8d2e416a3b3d05720a203cc7ee81b901ea40ec0788e8b01fa414c06280c30f1640dc16e87670c3a1a423c5c0f501e2030c60a82bf266d02de0c0905a812b03cc7ee81b901ea40ec02f80fd20a6133406d80c51b9a025427c86990d2e124482c905b0c6640dc5da878b104202da319d2d5030252343198f8a8f1703141f08741abae413205bc0fd20a603d481d869720b6133406d84f9092203cc7ee81b901e23a2c06280c1085622ec296861d1ea2523481b91e710ea165c2ab92d9090d02560798fdd01e23a2c02f80fd20a6133406d88392ba603d481d80c51b9a0b84171904b20b6025424492d50e823e2a04ac0f520760b7481b82e320b603c404a4063a0ae1e2c0319051016e3c4407a8e892075025604a8809182902de82b878b00c6414405b877d0ee63a2481d80ff01f6306205bd0570f16018c82883f5016e3a2c07d80f920763f74171905b03021244a1e40b780c6414405b80db1d1240ec07f8fdd02ae064c9539024a4db063c7d7406381fa414c2669609107a20ec40b88290ef6018c81d80f501fe3c447ee84952879018e07e905305c20b8c16e904b206e49b47888063209a10f48cc843f1d15018e8b290eb0aae15640c580631f5d49b618280f11d1627bc07e90530c9a10f4826803d09260f8c73d841104ea49b2b04c0fd20a6036c27c849509263c4482695f181ea57c481d478b81fa414c82b878b1e2203c407a80f31d1640ecb0486991d124164828843d1cd24132b04ce8b00b23f7407e9053099a036c41c95d39e064754af996229e07016441e88390ee63504001806c9d1303f482986970d32416c78190588f1703f48299057099a036c0398e891ea2016c0e187830f1620e440184f90922126424a904d20a217542ab85950a4e3b0621d90549d1303f48299057099a036c06280c3017a3b047ee80f91d123a2c81d80592ba6581e8ea95f3a6fe3ebaaf8c6992bbf10f482c55d381fa414c06d883909f2466424c95c7887a4132acece8b006e016481d807301fa414c26680db018612545c484f905460a9c41c8c15206e475480193b31f5e0db48254ec180e603f48299057099a3b04ace8d40ab430a8c15582a7200a4cdc81b559d80b22b047454ec181fa414c06d876f107213e424c904d0876415421f8e8b006e3b02ac5c05b1ea1561634b903a820303f482980c509221254aeb905081fb040c07e81011b96373c4f784f10c9a4feaabec809206d55a60dc81b720ae556e3a2904a820303f474581032076040482a827b277f116482c4c199d163f7426dc15720490406081903b05c603f4745805901ee3c4401b807302023f7406d8edb0ede306482b84db03721e0a60cc0db020603f407b8f1102023f7474580371db630543b8877b2076030c60c8faf031e0f0c044903705464cda60cc7710ef61dbcaad904d020640ec17180fd1d16016407b8f11006e01cc0808fdd01b6306473a8783209606d47a88111277e125c828856d07ca06240c583c306da40da9dfc08d01160a9c0c593bf206d306606080c3017a) (ReplayFast.packedGroup 6 0x3f4829800520ae133400180db03b616c40dc8143209647fc7a8816d209a07bc2ca88030f8207b4b118153020907be00290570a5a149c760904e82db126452990ea8287001482b81b901fa414c2d881db0006036c060816d03da535c1d4903b01f6050cb11416d800a415c0dc80fd20a616c426687b902ab21bc2cb410f80be413a031c0fd20a6001482b84cd0006036c07880f501e63a2c81d8fdd00b2018c8ff904b07520b84a6b96070f71023e3e081ec80c703f4829800520ae03cc7ee85b101e23a2c06d8f512c4656ac3de87b90ee6296c724808f2b8e413a002c00301fa414c06d81551fba18cc002904d03de3a2c0b68e49007a1dbc3b887750f461dec3df80631f5e18ec875923703da3c442d580f5229640ec2ab83a902d6412c087824e8c7705547ee806302bb06347d74063800a413407e815503de05b47458e490ede2044031800320a6030408b818528de0572155c1931fb907be0aa8fdd01e23c440c980fd20a603ec81d869720b61d1407e905301e23c44002904d21d61dfc3df80fb2076018c00181551fba18cc36986cf01b603046e6904b07a60ea45c081eb004604e47a84063800a413400181551fba18cc07e905301b6062c0318faf055603ec078903b1e225304021849921d6466c3bf87bf0d2e416c3a2904b07a60ea417089f103de23742d984cb20aa13ce224904e8557018c7d7818b000a413400181551fba18cc07e905301b63a2c0b68e49007a4b343b78775246e3c443d187bf01ea07b481d85ab0752452c825855723fe05ac0878f5080c7062c002904d000605547ee86330da61b3c36a80fd20a6036c0618dcd00c63a2c0b680591c924b343b98f1101ea18ec048809320764614a08903720a213245da406383160014826800302aa3f7431986d30d9e03f482980db0182373407d80f120763c44021849921d602543bf87bf0d2e416c3a2904b07520b840f784f30046562c4704005800a3a2c031810588aa4152031c0051d1603c478881551fba064c0028e8b020a03f4829806302aa3f7400186331d2a1eec3bd85b3000a3a2c0788f1101f640ec06d92f501160aac24a83ef20a118ce0db81b52096093e8ff8f50820b03c401f8f1080c705547ee80030da61b3c0608dcd02a6008c7a8400582aa3f7407e905300d205b41278f51036a041482a85b3000a413c21e808f0eea1efc93e819300c500162948004844323bc7d7410582aa3f741278f51036a01a40b68059000603f482980db0876413c265810501ea014c81d82210ee62ed481b822b0c6601e403a90511f5e045c7d94633800601a40aa8fdd0876413c08280f5207601641278f51036a03f482984cb01b605b402982210ee62ed481b86332a42412a110c069000630540478221270d18ce03481551fba10ec827810501ea40ec07e9053099605b402c8e750ede114c047424f800603040a1c113028505b60aa80030da61b3c0608dcd0046588a0aac0030da61b3c0608dcd01f23a2c319904d02da008c0aa85cb0aaa114c491416d8c66413405e80c501863e2481d80c11eee3c4407c8e8b01fa414c127849102d90aae00180c3017a0a8c15582a7200a40dc11080551fb60a62319c0c5018603047bb8f1101f23a2c07e90530c663ebc3a0819125991d0606080f91d16000c36986cf1b9a008c75546338182030c0628f771e2203f48298499017a3e2481d80f91d1602544598e330ef218cc40885cb229627140aec55702b918ce9bf8154812b000c36986cf0daa030c6e682a3054e02520aed16520a102568c29036811f3a2c81280639e2203d44f740038c663c4407e905301ea40ec3c580fd20a61d0482784cb0c663c440479055012a3a2c0798fdd01ea40ec03187671db6000caad815d00b206dc73a94ee8ecf03f482986331e22023c82a80951d1603cc7ee815d0b6603d481d806301b61dd43df87451e26412a3a0c741209a18cc78880fd2be2414a3a0c08f20aa025474586331e2203cc7ee815d01fa414c2d980f52076018c200863b1c921ddc42086971cd2416c82883f5255618d42354633812a3a2c047905502b61d9c05e80c500c6030c3a08fdd1f1240ec04a8e8b2b4238ca127ce3305460aac1539005206e0154127860f0c65202626490508ecf124443a4741812a3a2c01b808f20aa018c07e90530b663b6c0ae87710eea1dec3df89c31f5e1d04826943d092212544044741812a3a2c0479055006e3b6c3b8877b01fa1d9c829409581fa414c04a904f01f6063e81d86990277112c82c409581e23c4403980f91fba03ec81d808f20aa018c07e905301b604ec82680950922125482883ef220e533c2ab8faf031e06cc3a0816b020e043c0a48f508e83132c02f85b323821e8c05d87b9061a07ba04ac0fd20a603e47ee80f11e22023c82a8095256104ee07c8fdd01e23c4407e905309324ac441e88170435023e04780fb207603f4829869908be4162047c7411e2204ec8278063018a030c05e8e8b020a3f747c4903b171218cc60a808f046202f406280c31fba3e2481d80fd20a618cc326803707c230643be8821102e453478c84110d2e1bbc64993672965306605e80c501863e2481d85cb006e036c459808b05460a9c0c59037040a43649d94b8989221d04788887581fa414c24c904d00c605b624a8cd120a104167888e8b01fa414c26580db03b6)) (q (ReplayFast.packedGroup 6 0x13ac8298fdd01da4134023800300b606d4971818d1f5e4fa406c82db1cbe414403c84c9092644720aec15d1ea20424826905320aa147c2d580630e2a3a2cac487710eea1ddc23591b110be2104326942d0aa239a48288d750cca2c145924715a09a415428f80630896416438a84cf8cc22caa0aec15d0392495482690530b56018c74595890eee11ac4208e6920a20fd42728d750c6a416c267952511ad05760ae858128b505767ee904d20aa147c031937f02ba2ab23c5c03d1db51dfe2738a59284a124478880e309f11d9e2cf9212854f12ac82884c9087e10f4745905901d20fac41c878305b60a9c54f47418aae453a31dc4511d150fae24884ab101213e201bc0dd00c6409401b877520ae1efc1f54633889a41522cad037078640ea26dc1bb0f461e0c9cb82db07260d6c1d2904a87f306d4ad58529027e1ee21e8c45120990f2e228905286df1dcc8124369a04a0374965435dac3245ea184c2db01b10c1e270803d209e007c02d8063000603940da90ed245e29343b7861f0f461e0c3a282db209603641c581d3272e3eba15ece8b00c640944f78a4723b63c4209fc81d0f2e10ac008813e806f03b40318037204a1dc43ba877b0f7e022c9ce89c3092221ca155c1b901da018c41e883f1e061dcc3df902525722fac7888309200a476c81d4007a0b2109c745806310421dcc812806d1e22001c4f78a471176187c17b9210854f48445234299a066427c16d868920b61d14995424f8b6616b47ee915520ad08aeac4849307c6511c3b8422389c214220d3cd6d0a99050e294924f2049018e031814281fb10e4827406381fa414c22d80fd20a6018c7ee81a70b9a415c82a8451209a11742229059209e1d8c40f881524be3cbc80241a7a0aa03f48298451209a018c7ee8003029e3d440e4912904461c8c2c181a720a250bc82241a7a0aa069c788849723ee4484aa6422380c63f7482a814f1ea244a400181c91dae069c9bf81ac83df3a2c0748dcd03de0a44970904b237a40dc4f78c150c1e44420f7c0530006478425c9379182903f607e81a780de050a07ec0fd0287050c1fc40fd81fa4134001804e8337115c82c41538d26416a0a1c06324523f72082d2291ea103f67888499080213c40318fdd01fa04140a980c9257a050c906415380c63f740808e8b00b2126495e815305464bc43c0884111ae16aca0f819b24920724755419b80c63f741e583d105464bc43bc904b020237340f99011034e0b9c17782bd20b61ccc7f984e90336415c828926f1f5d069e82580e300e6069a0a9c0631fba4af482581011d16016407180730006054c0c590eb0ef20c8c16d81a78f0607040de955682a7018c7ee92bd2096040474580590932038c039800302a620ec41c882906460b6c17882f70f06400c81b905b038206f482b950f1ea23ebc1f2905082a7235c2d58bf88287412c03e807f01023a747d79037097a0d744ea410581fa3a2c788903b0286205c07e81051e21050e24c877d11664aa434b82a3054e4014abe905a820b40ec74584990086466460a80631fba056c0a690551ea20414223904e820b0f8420885fd2932069a07ecf1101fa005c00c804d200a041482c860125d2126402180631fba04040a18153209e205c22484150a3e41520a9c49901c6018c7ee877d107a43ac27c818b032216ac90e8fae8287126402180631fba109c1f0956f0822187c4098ff3103a415c8a6852d0227069c7a8410588be112c82a8a67209d040626784cd20b63fcc82b406380c6052c7a840fd8006449204ac4991fdd018e9bf81571d16000c0ac806320a902360018063a58a11548268faf031a052482b845b0892414c9d680ed0b6205b4002c06f1e21000e031808d1e2203c4a9b808d1e2203c474580f52076001482b80631fba03f482980db012a40dc00182bf182902560dc85b1099a479c3df94708007023478880f11d16016407a903b000a415c0318fdd037203f482985b1099a000c36986cf0daa036c0618dcd04560a648c283691f5e412c03a83a92155023607e9053000a415c0318fdd0b62133406d803f032605b4826810114a6022a031c00520ae000c06280c101863ddc07f8f11207604143d3806305460a9c04a90371f5e06fc11582990322042c9474063820a1df406080c3018a3ddc78880f91d1600dc03180fd20a6036c978935f011a413482884912845041606080c3018a3ddc78880f91d16000c3b99025029a044c7a840638aae018c0828faf0286064478841438aae04147d7806301e6045e0c68fdc820b018c0c580fd20a6001482b84cd0006030408b89bd0306412c1b781c5206e041478880f101ea03cc745903b1fba479c2d883a90f7e54dc5f541058006018c0c589bd2096045c060818306de40dc0029057038a03f482984cd01b6041481d80ff01f63f74745805909b6398a082c00300c6062c08b80c103060dbc81b89bd20960b9c0029057038a0c1415381051d1603e4155410581fa414c0029057099a000c36986cf0daa036c6e6806900b200dc98588e1182a414424c82232099018e07e9053000a415c266800301b6018c78881051fba03e407f8e8b2076050c0898f5103de46d40a98fae83df00dc02c807323821dfc05d83070111054e07f903b01f23a2c04a814d11a1044e08981a68287001482b81bf0386555a082c0631e22) (q (ReplayFast.packedGroup 6 0x415c3b1881f23624b3caf94331a39244ac2674137a09e0f8428f805f03b600fc03980630006372c6e781090a520e5482b81cd07d24abc21780b90c3e424c09b82cd002a1e643cf8331206e20544308211082619442a643e98a3e208c42f88050a950e563c791430ec50a0e827905500c6414c008818b03223ebc1368f5105523c3c82b85ad05050aa603185ab0506415c148c56d28de00bc89c42838996070c2cc426d838e0f9489a91290222518c9a2425388da088482a806301be06e40c985af002207b422887bd209a20843b1887484433a2c06e8036839312a4221844520b23a2c073903b065209b201bd05520a23a2c01c805900c600dc82985ad099a01b43b787750eee207442f884109f2124410381c9209a1d8ca9f904e840f21bc40e84cd0b5a414403184e509d2413c82d85230d2654f43148e850a9e1a2437f859307d247548be41c9a0aa00dc82985ad1d161334031803900da1ddc42084f90922508c2ab80b79d1641548298063007201b43b787970f1e3d4404a886f0b5a133405b904f0a46164a05bc2d32bbd02560e481cf04423f7201bd0551d16000c26e80370a12137401c80630006373424884a9094a129c788806d06d21dbc0c58193032220043cb8fdd1f5e1e3c77682071ea20b6c1d3829125f2412c1ad81c5072900de2808e8b006e113c4f78a4708720ca48278f1109460a0c7d740378b56415401c8063209a147c036876f0eea207442f87630aa2413c221866120b1004604a8011007e018c01b80b71d160da44688491054610c415482530c1e11a2218c03f00c61de405b8e8b0f820da2154c2a30106000c60a93b5055102de008843f20a61de400883ef0862124422b90590d2602da218d053209e132c008803720aa1de4071803f00c6000c045877d0f0220843c88841026a13e495885ad0a6e3f7482b843120da115c82c86990c3e0bdc81d4779806e414c071803f00c6414424a808b0efa1e4409a801100c600fc829905520a212541b48e8b01c6022c3c08841099213e429b8e710a3b10fc8274037a0a600fc031851d1d1600dc828849506d100de28e8e8b0a6a004482980e3007e018c21d904f1b420da43b787710f2e1e8c8d88135006e3f7427a877920ae5154082477980c6038c21d904f1b421ddc42084cb07de02042e5877f138a296201bd0530022100452b803720ae16ac4e28bb30bfe3eba28ec4550023414c82690eb0efa1e4403192cd1d1600fc6e78aad20aa004428e8095026613cc875877d102e20843bc849900e6017c1f0914d1e3210443ae86ef046e193c1989108812b04240859556802343ac3be879101c600fc04a801102692ab6875877d0f22038c28f92930022025254fc081007e018c812836909221754a678a598aae16547d74a57832616c401b4a5380e6018c00181090386471c84982db0f323bb43bd943d1fb916560c8810b0ede1dc43d1877b0b2a05aa4eacfaf03223a2c06e8063000641349668fb520a6415426e89c38ba614222cac191000606fc0de90572096139c52b8f790b292306a858e5d0311082e105845b1d15082e460904f00c603944e1876f0eea1efc4ea818b03263c44105856d20ae27c652d954293ab1374001850900c616ac2e381ed0372415a4e1c0e5007226f6031806c9183018c22d8e8b00720394910904f08b63a2c07280391f5e06cc0c6853509e211b403181ed089a01b4477904d0ede1dccad2881d0f2e23844e092af1ea2075c9d643d1831a042c031905511824a4c1e88e8a91c3000c82284dd0f4e49ec470903b1f9e0bd4b1048e1821606cc3d3816b0aae000c82288d720b623848a7904e91c306cc03a805f09b23c8246bc06305ee0c0c81d8873209523060d9959520a603947da904d2232155c47748b38366042c7a888b31d1603948ca8fb50f4e41340b588bb8aae4462459cf510216018c228904d25261e343cb93cf10eb1114827487381d649422ccc1090a5a4004a2a44a38b5621cc7ee85d30946070c97d8f50894741542cc84a3209921ce03984d700be018c00181b901be064c8dc81ed05b61ef4822879b039e3d442969092850700fc03984d700be16ac031810b037e064441f90550ba63f7406f89c325ea46e43dd82a305b61e940b5927b0aae0d6c141953b279240da41fc10b09ae018c29188710aae446482688098ec6594c94947678a5a550a0aec15d087e05748298e8b01d200e4031843d087601b482c876f0eea1e5c3df876705a7007c00186990d2640ec169905a8ecf41542d5846b20ae17643c781c91ea111ae03181d7039a074c7a88fdd1f5e0634ad5415d8b56414c031904d02ba11ac0d884491d16562407487750f7e111c3b384cd20ae172c0e98fdd1f5e06340f64767a0b2018c8298e8b2b121ddc42085ab0e2a414446b8699092240ec3b385d488d7057482685ab20a611ac2e59057099a202441dc0632b121c543bb90511082235c3e0c4912a7d11ae0ae904d0b56414c03180031b9e3f74076846b08923a2c02c95890e2a1dbc3ba90510f2e1efc04084e501b2154c16d81471ea22304ad5818d1f5e397c82b8d4111e624fa235d0531fba0574826846b20ae13340dc87c11013112474547c181da16ac03180032b121dd43bb87bf108207b446b85530316064c2488b2b1e2255545de446b8b5611ac7fb8f508e2b56249188e6888d7) (ReplayFast.packedGroup 6 0x4bfc7d78e8b2b121dbc08889f1209d0446829803710764132082c037209a003403187bd0ee6562474584f30f72018c01b904d0f7a1dccac48e8b1042415c0028fdd001a45343b38a5b011b02347a84101800a3f74006844104150016006800302223c4400284dd0952270a002c037209a0204031800320a60014745805901d256243b787a30226041482784e507ea040406c906d1dda06c40e590571f5e412c26691d5072605ba080c063010200348298005020a413c272844724523d4401b904d1d1656243b980d320a63a2c07480590006045c82581c1026e04047e78e63206d04de82c856b20a5045e82c90530606054a082c105099600340898063006e41340028e8b2b121dbc3cb877301d20164001945520ae172c4e2906d1f5e0b6c03a81bb0f0d044e0838109022500160028111801a00dc0888faf0322004422d8e8b209a011c031836909222752088c037209a003403192fb1ea204247d890570222045c82793ad01b9045e220800c8223003497d8f511f62415c0e1810900b601cc01b904d00c6000c829801101c6062c08884cd209e13947768449088e0b6c8d682bc8223132c06ed4550a5a1e7c41292ae806f003403180371e2210ec82780dd20a60044071819303223f747d784551d1636843b792fb1ea2296c7d8905681bb11340064037806e0034229844d20a641642748152806f12acaeb400d806e04dc006843f2099003608b818b026e0fd42728037001a3ebc0889057037e042c06e8f1120aa018c949878d0f2e1e8c3c7816b1ea2155c24384a920a646cc0c44117826e037478880370096044482b800d1f5e41540318003014212a42559053209a16b428f813b0a96154429386fb02ba3d444f49129022d04ee085806310b621648d8879725261e3c0c6818e826f037478880370096044482b90550006413c29181370142124425484ab20a641348a695ad043504de088905720aa413c29193ad006e00347d7810b01ba3c44031818b10124134255845120a616b443884570aae4164a06861f0c8a2cca01bc11120ae00347d780dd1e22415423680031d1600dc11080e720a640ec26e84a903920ca48278137031656c441f41378a46018c75c8bbd209a147c0d38762822300347d7810b01ba3c4482a80031b9a044425484ab095a12bc829904d026e027409d8e8b01d20cd40c68fdd039a51f209dc11101ba3c44255904d0952414c24890550276413c10d8813102e207441e87012562063e7a88189a34a3f7209dc11101ba3c4409b809d20aa12ac826851f008e12bc248800d1f5e042c031813b200a062494987950896206c82c8601082906260c68fdd039a112c0c68fdd200a4154826851f0006416430d92f30c021984691413b822203747888137013a12a482991db031d04de82a80dd1e220444255904d0a3e011c2549053092200347d7810b00c6000c09b809f03164a4c3ca881b082a17f412680dd1e220444255904d000600347d7810b092212a48298137013e062c031905525261e4c3ba95891d16011c28f87951036086c8278415200a180409d4137a0aa147c02380630096014474590052b121dc440a91b1082a08fca16411182220074a2e411199a24134273800d1f5e042c06e8f1120aa018c00180a103164a4c3c687a302223f742458c890aae05ac0dd8112822341540068faf0216018c9498791036646cc829813703ae22ca087c5cd0a1100360069057021e062c148410f8312414c82a80dd1e22003482b84e70ada50948268063021e3d4408492930f1a20743808e5f209d043e0069057016304440a440ab902e20f4958400d8312414c06e8f1120aa11b403185ad015606540cb8fdd037202c407681ed0f7a1ee43cd88270f1e3d440e7800d209a12ac24484e5021e081a006c0ed0b5a018c0dc81ed0f7a209c3c887b9010211b4001958d0012003410383091a81065605580dd1e2211b40c49053044241542d6858725fe12ac256904d0a3e2e4c2ec85d70eae09b45cd8f510cc20e5482c844b209d02ae06e8f1108da0624829822120aa16b4266806303164bfc24884ab209a011c28f80ab09f220f440b8827082a033c2a840ab8312414c82a80dd1e22062c236822125fe12ac82680470922473c2d684cd02c2018c05580a901da03bc7ee903b04da0aec8ed8f51206e401429382110f4223640ca42219d1603a401b418981ba3c4400184dd095206240c5833e8313000c06e8f110952137419f80dd1e22062482b84a909ba41540cb8fdd091202c62d7806307be0fbc1fa904d209e147c29180b0831315b493840dda0aa000c041803f01ba3f7406f819304a6004482b82211f5e15b40e99119208a413428f81891ea24b8c2d589c4831315b41f288c103120dfc981942e844303747ee825320ae064c0089055021606cc45981d7026e1e44ac683d1209a1eec88c87a514b904de3de88e081bb41540408063026e3a2c06e902504423ebc0c88fb50b2a004445d904c844304dc236822120ae15b4897846d026e088482b856d0506413c27390530022062c1f2912d05523d42141c46d026e088482b8e8b0506397c7d7428387ea064454f4137826e111409b843f209a139482a9053002212640c581911f5e09b47a882831cbe415a141c0e3099a149c5294137a09e4154031828309e2114422e904d20b2147c09b8f510662)))) (q (q (ReplayFast.packedGroup 6 0x412c0db802720aa0014828807905de003c82681171e2200fc06f80370c7604ce02c8132822f022482582ef036e009c82a800520a201e408b8e8b00b200e40728133a35a3b6a08bc00f209a022482582ef004e415421f904f00be0f2c0db800520a201e4031800301da16cc9b591b91082044e0c583eb2619003e044904b05de06dc0139055000a414403c851f01463a2c007805b0012017c7a8904f0162124c088c44520a502c6002905107c6011c031840f10262064408879308f604d42ab818b031a542c7d7400f800a414403c802720aa022482581b705de028c745800f01da037c07590531e2240ec22e90590156204c40e8e5b10e902ae002905107c6147c0238413081e180424883292009003e002905100f206dc17780a31d160f8c28f804700c61e1c3c293190f22205c8ec87b9081e124424b8f1100964bfc960818b054621cc949903b001e4f0475d90368147016407291ad0f150226013905520ae0014828800303b2028c2708f81206e022482680470a3e0f8c0558e8b00b203943c587710ee6205420784971e2201ec7a7905b257606cc0da8faf01623d42055c02720aa0224826851f20ae00148288063000602ac82d91331e9e3c4403e84970b6e04160858fae81570224826804720ae076400180a309c23e0481b81db000a414417480ab1e9201f403d8faf034a3bcc78888e7092e2372055c45d20761a5482c4089814618ec072803920ae076400180a309c23e0481b802720aa3b6c3b8877b01563c440c9808907860a8c81d82f525d902ae3b891b10ede1f243b980e5007201640ec800309c23e0481b8387000a4144031807b19ba3ae47a793851e920a8c0c5905b152a0b6c81d8ebb25760a3c9c1800f03664a5a051c02720aa415c002905100c6000c829803701da16cc788807b1e9e416c0558e8b00721c5476d904d0ede1ddc34b80530f92210481d83eb01464f0419482a3206e40141088eba815700dc788802720aa414c82b800520a204148278113209a124c05581108227414c0019057006e3c4403d8f4f20b61a4c0cd41118926086a082c00300f63d3c82d81d909d6036417a9584804f009c82b403783260042013c105006e04148268047000a4144013904f07ce134403185ab0b8e414c07684930e2a13e4745883d08be208440b8c3b20b104160029051004e413c1f384d100be01e40318003089a115422990531d164164076803900da007c003876f0f4e2074216861f1e9e412c0db8e751cc640dc00a81d303ae3ebc7a8818d24f61db48764037800a4144013904f09a2017c03c80630006413401b84e108b61164745905901ca2934917801f0c3e1dbcab4878305b603640e981d71f5e3d440c68306806f41340029051004e413c1f384d100c6414c0768493006e117c7459589149a1dbc3b9861d103a20448b2847d0aae1a0c82d873f0e7213bc5be8298806f4134829904f20b200dc7d781d30203007c00186990d2640ec9b6905a806f007c002905120a603b402383e709a2017c03c8003021606340088f110d321a4c01b903b20b6401417b8f4f11d2412c40991bd0eba40dc10682bb053500de00186990d2640ec82d82f723f5009e002905100c610ec82683e30882414c07684930892111c7459059001b19747ad4005801a00147ee80271e22064c0088441004e3c440028fdd0326004401b904d008e0034031820b0922116c1b48e8a804f00147ee811120ae06e408084a920a60444082818b020212a482980051fba044482b85b1099a009c82780ed0922003427c844905563a2a088c027209e00147ee800d1cbe11247d78e8b0e8223ba082c0051fba03b40319057020a16c40f64027800a3f7408084a920a6124401b904d00c6372c6e780271f5e01d408581b3031a045c09981130222020400182db01b2076482582e705c240ec15d94ff053504ce0028fdd004e3ebc0c681b3021601d40898111020212a482984ad092200dc826808100c6000c6e58dcf1c5a06a41bf811705b603640ec904b05de0b9c881905a822f132c1f0805f01da011c3c1878710ee1e3440988210266104478c82372a4d009e0898101095e12b40068dcd004e067439985c91389009e08880030102044c0e980d90ada51bc9e28019013e0e840134113820212a48298037209a132c0028fdd01da12440319057020a06e42d881ed09f2063441e8faf10421d9c8a64111820212a482984cb000a3f74076849100c6139c2409057020a06e42d881ed09f2062c0c688391f5e296ca858f50820300147ee8037209a018c001810120a603b408880d5098e139c82b8105037216c40f6818b031a4bfc0508faf1d160064ac481850ede155c0aa4111822200147ee800d0226413c2ea94110aae11247d788ef1d15044e0888005001a044c74592ff2582045c2e093770ada596208bc1131d164b0497f8111000a27149bb857d0915044e0809053099600dc82683e100be04442c380051fba03b4023846d00c6372c6e79589149a1dbc40e87a3229a1bbc08985ab138a3ebc03a810b03660634469816b24f61d74ae58511065e17b48bb411380c604048298037209a56243ba87bf0996017c08880051fba03b4040800308d6036416d81131f5e15b4245411380ea06cc0c694d8822300147ee810120a603b401b904d00c6415c26681b90b6204140f6818b031a) (q (ReplayFast.packedGroup 6 0x360048e8b0002001482880630882111c21d905320b24134074849307c60032004c001087e003c82a800920a60004002905100c6413402383e30926147c20794291032155c42f844b20b219842a885ab049d003e224800080131114000c0071fba48a482780071fba000c7a88009000214b4294905720aa1ea40c5806f1e22116c008400180023d440029051209e1964084800520a20f9c26880071fba018c0018dcd103e208c414879d08fa51544e0959f20ae3ebc825807d1e9e2a54a48937b06da0f143a1965e80133d44827800520a2018c74580390012003c32c4009803e3a2c0008f51209e14b4294905720aa001c7ee85cb039a00e40029051209e0f9c26880630012414c074806d0ede2074408909f13fa009c23e4009a09e001c7ee800520a2018c89780090aae12cc4fe8f1106de20aa00fce8b007200047a88109000a414482783e709a2001c7ee8063209a037400f90570a5241542e5803720a644bc2ab89fd1056208440b909f0822194c9df4037800e3f740e6800520a21344031958901d21dbc52688111cf64594013c6830aae59b482d4009800e3f742e58003044500067a88109000a414482784d1000e3f740318003092200048298009209a037482b84e1021d007e02392af001f208c412879d0eee02b484940099ea20004829904f00123c4431d800520a2018c226814320a900267a8800120a60014828904f09a2001c7ee80631b9a3ae40cb8faf0376002481d84511d1600e407386330a5201b409f876e80133ae402992410ba100062488109000a414482783e700be001c7ee807900c6000c24a84931e2241340298bfd27ae2dd40c581a31f5e06ec00480e901de3a2c81d845505760b1482a9037200a14a40008211059900260dd8109209e001c7ee800520a200243cc879b0f4a40cc0b582db0ab2415c0e68f7709de416c17182e920760aec81b4009837604240029051209e134402f80071fba01e4031909328aa14a482b9055039a1154745803900da07bc26d876e800f002400790530b6203b4002905109a6018c003904f003e413402383e309261c5427c8e8b107a112440b821720a9007e003904f001e00dc788800920a616c40dc800520a201e4001843b087e41547458059004e0a9c00f4007801e00dc788800920a616c407681b9000a4144031800307ce00fc826800720aa148c742882310421efc41e81131d2900fe002905107ce002400790530b6203b4269806309261c5427c8e8b107a012c4108e84800f003c01b8f110012414c2d880ed0372018c001845508a6001c3de883d022607b200fc18b2619003e00481b9000a4144031800f209a011c00f803f08b61104745904f01ca01b43b99032807f4154002905100f2003c826800909a606e400f80a31d16147c1f18063088a5564827401f8012022400f803f1d15012e00485230ece14b40469054807f111422d904f0a46415200fc089015e0b6c007904d008e0014828800909a6018c01f806d0ede02ac8278a4d0a46296c82a8f5108b2012c04a90592076007c780861e8157000c22084df0886415482c878f003e3d4406c8095800a41440e789910129022605780891d16003c8268047000a414400484d300c601b43b78775103a217c957904f088241542d7938e81130014828800f209a0f8c0048063088a116c827950120a9012e00182e105ba0b8c825903720b601fc940403f8f3a1dd4057800f209a011c4de400f801e00fc7d7807d0096073c31d800520a2002426981b900c6000c02c803901ca01b43b78775103a204478a87bf05b607b406c84e309be416c82783e70cb2427c2c4868b08fd012e00480631ea21144745803901ca01b43b78a5b01f900fe004800520a21564477863a804f00e476d91e324f9003e0c581931d723c42004c00520a2002426884c9209e414c00784392099003e82b8027000a414400484c920a6135482d9055001e3a2c01c8edb0eea1efc3b888150ede1f2405c84c70006147c1f1840f0922125c238846f1e2223bc03d8faf03a6005406c8f01206e235c81d818b27065554802400f800a414400484d1209e13240884009801e416c044904b036e009c82a9057000a414403c800300123a2c01c80e51db604cc3b8877505c20b9c3bd87bf2076005401f846b03a63c442d98faf0576414c0c68fb519ba4132004c00f20b60224825802720aa415c00290510006012c00480ab05c20b9c81d80151ece074c8028faf02160634058845d08a24164826860107c65634209881b0f2902c682b800f20b6000c044904b0096002405582e7002a074c7d7818d0216075c7a881b7004e415403190530b6646cc1fc851d209900260139055000a414402d800900be3d4482780df20a610fc826851f092602c206fc05f10e9012e82b802720aa076c03180ed01be03ac8298f11207601ec0258f0108ba49040e9905925ba1144802861b209a180428f8b248157415c007905b09de022482581b7004e4154002905100f2018c00187870f0a1e0c40b877b0f7200fc788807b009602ac0c5818d01423ebc24881d301b20bdc81d83a903e216cc829844508a2413c10d904c815706dc002905100f21e143bd87830f7200fc7888787102e018c4398e952076414c22e845120b202ac826403f836e018c0c98037260e21cc0f582a320760e9c886400f8112) (ReplayFast.packedGroup 6 0x2645738491019e0484570409995aa040404c8ae082031d4456a8117152e19a42a985330372541c0804117822e2b840678ae7020a2b5404cc1b5013251e208bc1d703922b9c0e7944b0a6a248c3a886f515ae3e8c56c811715c625bc56f865709ea2b6c377850d1e7a41a4a1783512a6a599412b94c515a5045e0e4811715cd075e0e48ae7022e097457141cf839219a457341c995b214cc4798ada83831d5480541b99f4650fc56f41b5819e2b9c08280cf15ce2b5404c8ae304ae1a0c64281b91579041636e85fd020a2b8c32981b515ae07043408433112e226c445949d157a4dcc5398adc83830414571918307361bc4569871b06662b6c56c81bf8a1a3e32082c5fd020a2b5c32e81b4820b2b6c56c8667289614d45188adf0dba041455e936f26e62a9c56e81bb8e321624b0e903e820b197408286810a4a095a0dcc2572ae208c49f984010a661b7442e88ad2a5a22542f393fb27de0c94a5c869d09e20a042368ad7060a4c4493941b595c206e456c86f5036a2b8c5188adf15b6512430141b995c2033c57341b788664d9c32441b58bca1d549c08889111e21e40da8ad307361d243408432836b1c6c997412da89a095a090cad70cf206d4a86841d15c61ba40db81211196095a090cad7036a543457186e9036e1bf4462889f0fea17f437d86db11fe23ec2bd858315ba2b6455387190a1e51cc096812108c222e412b8bef126211e410c91ba836f14d420e950d0cf258642bf8501224601bc3e541b58caa196c571950d15c106ce11f967283630d1497741a78052005ca02824a834342f45aa419b8196095c54d88a9196506568788614831f1cc41b883750672518a0c4c5f50c3105c61cc897c82df187ca3a40b1a45a02c20aec1ff03ee59247c380d882ab59a40b84153aaf2150c0a1c6cd0d5d04fe96081ae82771b94a1a413786f60a4c1cb8374826b19e437281790016459c065413384ba000204cca310cce0262080cad502022b4a04cc09915b5045e333944b14622b7c7d184bf2a1a1a0456b84f50a66044433d8abd02270c449f641118be640f43094105a3060e6c56983870dba0ccc9e9825681332b7c7d180990a66276a04cc10115a63e8c56c81db03be02644878adc82032b7c7d18ad90e36217445e88c5108e0404089811115ae2b6cad78ae10cd22a5c08289da82272b64a248ada82232b6456f871b1f4621744628101100e044455e936f03be4c02088cad915be1c6c7d1885d118a040437a8751117a22141d3831512d204143878a970cce2b84a4e8c3c81331c6456f944901310406a4d8100820b079c7d18ad903be14d40ed871b11b621744258883115a23140808adb288210040828e3d15ad041638d853510ba231408086f50ea222b438e87dd21362af408284f1021f38dc9d24105a1362af4a6980831a62095a04cc8db10d62ecc2008589243243948b1816108da13c424981a515ae026404985831cfd04068748ae681fb15143014037a48a00da076c50f141103ae2c18385013a4cec4f540e9ab9e4672072c57f2a45037e66f8ca48173537c75e40b78cba037a057cc571a362c8c68180af1a320cb437890c302720d343f8889b0f6502be05780b918ae0cb437080b717e6340c37980e52a1a4dcc68b8d0d0cba08fc38c85111d22346a072cd1b18ae02dc5f980e50cf627ec68b40e599ca039405780b91646199c3ac8d0302721bdc38780b717e60e043718ecd1a1a11ccaf3962b1f26197483b8d1681cb2c8c62b8125172502be0728d17016e2fcc33d80b9015e346c62b86e110ba22f444b91710f66558468c82311ccd039666180b90cba315c06fc319281653dc35a899a81bb108450b40b99a3a1bb468d8661075502de68d8c570e2e527a057c7171a3502ae341831922bd028e9bf8ff72cd215c204ac0a3019e0c845ee8095015619ac30e824d06b2405c05880af02b63a8a057c45708ba112c05740b1959a08e457040afa02e420c8449085009255bc78c83e11e3e207c94a92c081572f740558321015d02565ee80ab0642025433580af86a6423a04acbdd014602ac38188cf101e02545dd83b3064218741ac908f2116111c22c845f210a422475184cb02ae56fa04acbdd049a0c8404a40ad8afe2ef2055c66101470c84b1f824d13ce02561a99016811b362c81a408999b6358460b8cab204e31f2036c45d1829018e029892e80bf032cb1f40538b3a246c181948a8097361c01fcdc1007309d470240378eaa0c8c8078a2e804f199c4cc401f84ca1be4a0e4011870607e4ab9400f99b20cecb3b400d9d4233ca004c7552861001e39787211e4e482a002c00912f62e3a001c0c305ee491a000c0010022415a000c003209a000421c9053000a414400784951e22014c24880071fba2dd47d780091d1603a40068559016d00460038fdd00064134000843920a610f482c81cd05a5003e03180091d1600e40008003209a10e482980e900da1ddc420800520a2132421e9059001a41540038fdd09f216b482b81cd0201000e006905500123a2c01c8001000e3f74002905100c6373428f822b20a6137c221905904f240140018771204a0af478889ef0342174419492770969000e00690550a3e018c0048e8b000a41441f18001007208ac829844320b209e480280071fba000c40a91b1081e124424b8f112aaa062c0cb81052525))) (q (ReplayFast.packedGroup 6 0x71c63e86630dee0e9c5fb420b84ae071c63e8bc50d021a0c63c86f90ea212fc3a48c77070e269432e809f29fa0e6c44990911871071e33082570e2e071a0f8c419142d07be1c1875523de0f640e69308838f47e43758c62837b1ecc63c41b18d3a22b4acd80ae8337198c5fb4197abaa02ba0c8d193013d060e3708836830312341218315056e1b840c9956c808f090c2f3832f050a47b489d83910fca1f7c02387d9113a477c49b82af0ce619dc95280e10322125c17784d5037a474a0bec6e5288505d67ba814d1d59027e04f8c2681c704ac057409f815e04ac57940638fc257aa029c3530001001602980050196027c96f405380a616747c386f9000a25cc5638063121e038c36a87cf1501038e02986f912e63e1c031890f02fa00142ce80e302ea12a47e5417581c6014c0be84830d1e16743a9954b1f0e1be44b98313282e074439591ca81c7014c2ce89730af215cc37c8f8700c6243c0028ac70f9d027e02985531251014e07180530b3a4e9c04f923a828753745f040e3828629d4071414380a64e9c35e845901c6014c9d3809f028605b606986908287038c02993a712e63c04002835500a64e9c35e845b13dd038e2ce9565000a0d543a9874d12361b3454081d10af215bc6ba8053274e1af44b980cb16a63c6c22c82ff02dd027e2ce857909ba138c754406d81c605b2033cad1179a04ac5fd405380a600142ce87530af2019ca95948b0e9a1b342b78a8126fe071c0369287013e040e6b1866b2745027ea95835280db019c2ce948b0d9a1d4c3a685790ade13a4061869080cf167403380c503f648ec00280cb25bd019e0e5800512e616740338ffb060613a41d294ab0401019e0e5805300ce00142ce857912361b342b78a8126f601b406b82010286027c49582cf0062122204fc59d000a559404a406d8b3a246c3668a81000a25cc3a9810301b1019e002897300ce48fc7bc406781fe16743a9857929161d3436682f70ade13a40364053800a16743a9857900a603fc0338a8706fa4ec43a682f728c242b40364067a5864b92029c0050b3a1d4c2bc80670ae615bc0e386cd2512014c48d817b215a1a42033c59d00ce00143a9874d12361b3454081cb0206027c07c820103323da4ac18488813f00142ce875300ce1d340e5891b0d9a2a0408181432aca0d540658b5326fe35d42bc809f0ba6250c783918b05fe0e84a308ad1161a2bec5aa861f14fd050e0cb9264813f167403395650af21d4c00280cb013e518496f410381ae42b40bd90c0813f00142ce80672aca0d54acc87530e9a246c3668a81019635d437285ab25be062c0bd81991d9a430406b82ff29e61194306963f1d6a420c78f909702d9019e27480670d2101b64b9859d1dda3feca738a8080cf00143a985790186034c03394610401019e27480c300a61b34540859d28f61b2c180830301a65234340846d0ea615e403384892bae00bc00e806d0bae040c04f8a008207058400280cb16a6076c1aa81430c2e117c60a406d8d9a2a040b0800501962d4c36581db0b3a1d4c0818a0106aa050c03686168287032ca5d8231033617a433888a1114e22748b8880f028631048f68c8a8287485c9b08bfa82070074017809fa34e4812033c00529020664100400592e616742bc88fd02ea001408181fd03ee40240ff8e732a56522c3668a8112160064017809f0912050ca5f841d00cd050e002859d020607f42bc88fd03ee39cc4b9900929161b34540890b005e14042444103800a05d42ce88fd0ea615e49d381030286127c3a6839f1dd2313c0d8414382064e9c00288fd0b3a15e40a180c1189e06c41894153849a26620a1c103274e00142ce88fd12e615e481c86cd1502050c06985010361050e2ce800512e6288c3484103a74e16743a981532566522c3a682f70206050a0a9d3a702ea00142838ee8800b05d42ce88fd0ea615e406b80c501aa00149d384dd09fa3b1427181531ce500163a98b0701aa031406b81750b3a23f42bc81fd0b3639cc05284dd09d21394b148e8f0bae0a7424f874d0d9a30fc9bf83bd078200b4753818108be11540024181a0d630520bac59d11fa25cc3a9857907022a1c0c0817503e2082c2b781ef01aa13742748183274e1d34016801916ea0f0482e9499059d00162328a3f000a081e3308b5283df05d44b9820b040d05d64b9859d12f206040ba81ef073a3c6a105c8fd0af21b1c69d42078af216743a988fd030207c42b78381091200bc0c1890b0182167c51188ea83e31b3428c96050e9506061c0859d0ea615e45408573093e145c87a818083df1d4c9598ec5202107b60ae8f910bc104b663a8c6b025a31420f5d65d2bd9077e11f8b4e839f13ac91941c9a85e142406a93e51d8906e68e883bd2a5504860dc812115c106e604c80cf020a2b9a090c117092206e429a8121152e2b9a0dcc1172a1a045c0dc8ae7092204820dcc1b915c6026408b911f154e3e8c3aa86f514060c4455e937315ba0724569949302ce073a0dccae31f46280c04c81b915c6195c08b81c915a61c6c0ef931326e62af20efc099022e447c55381b903922b4c56e81670dea1d54a4981cf839e075e3348922839f2b8c32b8f3d04ba3edc3868fb883932b8c32b86f50132045c33c86e50eaa4edc82482fd0af62af456e8719262506e65738ae3020327fc12b4099822e) (q (ReplayFast.packedGroup 6 0x16840da800502321d4c95a822d066219ac10582270c9a105c20f82290e5e19f408280c9281e4a141de8200820b093436486d3004600147ed938b06a20b4c7918e83029e480c8a393ff020908a6364857f04524a0a1e5cd751d92118a198c29912664492116cfed00de03e402794130c1104662bf8501036a031c36486d300460cac2a985cb1ac619ac1ab8f85078a3fe40a5909b0242284c4a39146818f031c08c820b135208a61e483508233031ca5f872b0e5e0e148b38094818f15fc28081b5018e046411496431ac619ac33e916f012a08b419885cb06ae0f161268f851ff240a40a580b0866315fc3a9874b0e8e177462795e52b663fea116c5a1137252fa114c0c71ac619ac1ab8e14836b1d4c2d19497175d04662bf85010ea64ad42eb85a102321c9c0da866b1fd906d603780f9009e448a08cc5010afe1d4c2eb85a1256a0fdc3358fed01f21822063c57f0a021d4c00286e30416278c2a989a91fea03941fb864d29c2168433e916f018e1b5c2fd95190532118c1f88331045208b41a88401049a25dca4781b4818f039433e824d0dc615fc28087530aa653848b78ff513c619341fb89a9000a16ac36880c72b523984695829908c6100425c945f023206b4ae282fb078a06d67918e83063e451c0a78aef036a48b438943c5853219f412686fb120a0f14145c28b15490f16126895501620f2c80e414f82b60f140a785bc8797192c741831f09a20f9c2158bd91046217c2a783c582b6515a1e1c2f727cd0eae7bd9528872f1c6c46d4395a3ca53521c9c1db0296055c7ac8e9326fe4b9a1c8ce4b1fd6052c7b84371969646dc55a436f8fea4d3ca208b9e86d747b404f4369831a237a1aac6b722c50d161cd953503821d24061822304050cfe29f9666866b13d436f9361222e1da471b43318dc619a49754329a89e00c2189c6f71459044e1808113013e0b1457a80052bc20aeea05812082272bb408982bb1551044e57c8fa302260c4c57b411395de0c041948af5097e1a0438b81130ed24d84576411382264ff4a868aea86531c5c18081130dba0ca4575936f157e44f4a7e432982265844576431386522bc457785110b120cc457a83130aba2baa198c32915e22bbc2c48511060224242ae8aeb0cd210748c7936f084641aca1c432986522bba189c30126de0c4c55f43298afa1c5c180875102260ca4a308abf0662447c6508ae886632bb429b850d0e2e044c575885d11aa4d4c456889514710ca618087510dc62bd41948abf050e2bac4a78aec86532bd4189c11315fa0482089c1210226027c57c8aed15de14348ee86df060222f45188af70bd23202089caed15de197457a91dd0dbe0c0432b8af72a1a2bac27a84bf0d020c4c2008a170cf6044c55f4313a3ba540a183c31926c50c0657d8aef06021bac80a80052bc251fa180cafb0a72027c1808af515de1bac0908aed0aaa0c1c1ac8e10861308c44df4307abee19840978aa912060e9c88f88cd15d50c060678afa85df1a0c2f48717234618b2055c65701550ba644488790c5d0b9e37093c707b61c7418282310ffe47a416842e3a3461eca170c8930fd257aa16ed49f02410b6e445823f0c0d0b4e8bc81fd19ba4632166c58128c10b162a98a96855f19a44d4918f24be0aba15ec6cb2b750aee0978120855f28c4a4142ab80fe2a72154ca0f26390a9e3758fe485375254a04429988ae59f210bc0d5042d08363ad820c852317cc7f4428f8af63caa141c1d106d509b61e7960a84a7177c9e2424f8e321b02125c0691fad08de261967e8457195c472422383fa2d7a110c8fd16b5086e3aa895a843333e4aa6421781ae4f92106c0c11615082e2a991d0837b198c8ab419b8db643ca0cbc37f06e106462f48fa88203095c38b8101203231f2080c1b1032231dc33d81010eb2066c0cb86f7241240f4387419798f2064463b81b1032e312405781010eb23b9c2398c6d16364c84090419b832219a463b4197815e1b7c080819118ee1c5c0d8937318da143c0cd864d0cc6065c63c88970bd21a0c3789415113e22e404f962706560a04a47419b815e06c4080937318da143c3ac819118ee1b7c33d8717033648243098c790bc61b2c34186f10cae1c3ca0a90e1013d066e0c8841d18ed065e0c88c770cc606f20c8c0cf18fa19746318191189202bc0d8812126de049c5b74191815e179ca2489148203040463c86f903221d440cd819718ed071e0a68f96832f064412b81c7189230e418c865d29ee065a076c7f510ca03b20e3c1c7020231e432e950d18ed071e1058c77038e033c63e41c7841631dc0808c790ea2095c2f381c72b71082e080950d18f1040632b81008323032c63e4101832231f461c8319020106460c8965118ed064661c8319032206c41be83190dba53dc057961f189219f412b853313ae22fa0c8c1911871071e09086e3036214d463180af122a312414393208363071c63e820d187206c432682170dee23e40908c6302721d645e2831104ae579c105874b296a47c41dd809f050a3d7a105c1c718fa06c41068c39042e1bdc32687590e1e318c057850d0dbe048409c86f30a6a095c38b8587265106c61058bc50622095c38b81b0842f31e432b820b04ae2f143d9888d115e595a106c20b178a095c1068c790bd2195cafe8eb6841b071c63e875104ae2f141058bc918ee) (ReplayFast.packedGroup 6 0xf1c1dd82d3006d08863ac801d0bc207fe22e944a81ab052c05140378eb200742f085070bb647442d1826d006d01463ac801d0bc2110ca25401d858a07fc0fe91d1079228c40118051003a548c131801b01420a6c33f405180a207f403481211462028c11f9146803b4744116875902da0f3400e80d5063d00768e88051024207f41e68a31045a109c0728221003a00c489389991426451c32686f304ba08fc1749368844328c43ac824a80a31d640b68a3100a20394110824b87ca10dc27f93448443474400e8031224e053a072c26501ae218a028c1ff03fa47441e68759045a05b4518802300a201bcaaa80a117560c7a028ca3123a2014414d875903fa0f34116816d01aa0b3c18f912700361bd411082fa81ab47441e483bd05a6008c018925f1c6a118c05fc5cd1f3d028e509914704ba0f42028c1fd0eb208b40b68a31049a052c5099147027209741e8815b1e95008e02882af1462008a028c0bf00de08b40518ff700a20484080853f0eb203940e680d50182074c8928efb00360c4c131919f16e5035605180bf01ca0734037822d1fee014409081010a7e0354371944b0dea0a644e284e71df616a42b4813904ae31a414f865f1ec507360e6904681cb02fc03780a30706160c0d689c50532512a05fd1d101463fdc028812101aa1b8c63983bd079202fc9b28679049a053c07283c9077a0b4c8528f3c81cb44dc132944b0c6e460a05fc72d0b0615ec8a5911a8147039405f857b01460144127414b954a08ec8a340e5817e15ec072824b1376052a125d1d1076a54aa0a5c0d50af601449b294b70cf22a948a3823b0cba0232072c06f070606e4a3b40bf8eb21b8c07283830b061ebc0a5806f28ee02fc00c91268297035411680510242040429f80e5221e09342c1838302aa1d640dc824b06260c0a072c22d00a20484080853f0eb203940378ac10372052c2c486f52bca2db4a498efa82973e640a58ffe81cb014412840d580a203540728251abba093e09081b918e5039606a91d10d6219f41c0806f009a0b641dd952a81ab4744358858301aa4dcc33e838100a204843718ff72296446c639806f2516093c20782d681ab19f41c080e480a31b8c028857f1a76014406a825114623fd44d4850103fe0af46ba92ab003a105c8d742bd87d21822128ccb500a105b69148ff70bb5035615780518eb2014406a82bd049903563ac831300a20f9c12880d523a20bcc1dd822d02da48d40a38329205640341a18f4a81ab1d64128831300a20f9c116816d01aa0ca61f783df2ac214dc3f28b25158a569c59342518cf20fe206ac0d504722a920b6cb71024a02c206ad01f06222a92028c67d0d620fc4026937323a21b8c06a87070cd2199c723803127e209449c480510a060ca423184fb2072403c2d4816d23050ca6221941281ab19f435883f1009a4dcc1c083e723a21d6438783290d9e1b2c37b95bb292a3df49f89499080212dc20f84b1028a00cc6168fed043e0f341dd80d5052e0de4639811328560dc2026c38100de454454b804c881f0eeca2591830532199ca4643f18cfa0f9c1f8440da342097a1f8c75907e20fe6334935687eb0be417982d087e31bd43ac870f07d319341f443ef8a7614fc05743e9a28e4ffc90143e7a3a21d6437183830b061ebc88783e721364dcc04e83cd017e52644cf43e7a21e1b8c3ac87af07ce0fa41f5c3db02250fa6887822d0b060e0c0aa83e7049a04ac057853f02723d2a1f3c239047e57e405843e589d64aac33388c887c71d64532424b8272092c72943df968a09f4565439387263f8216fcea52cc908b61168759062508b61168a9704fe0b7c5d0812518cd0b7e1168a9704fe0b7c1e7c3cf16d50f4632987c285bf08b454b827f024a0b7c5cf42bd8cd20af438743cf824e314a13fcb331662194c13f414f98e60f340a7427f82422ccc13f8b308797048411f8b16844f099c11386a3290d0f161cf8f1a869f0dec1bb91ff06e90d36167867e829f053c7414331a46a05c2116c22d0eb20cc41898c66866308b4198944b0c9a19a43338d3916664dbc2068cef1a6603f46834331a89608b432686690cce34e4601832d1c4634fa181c6a32ce10b7e32b827e85a758344ac422da8961934334822d04fe2cc40958d0484ff097419686f10bca08fc4cd888911261fac43c87c7069a1ecc13f814d1669093e037928b05b1013616c804d185908b6a25866918ca048432683ff17821d643718287188a103408080fd18a508a644687b304ad08061c083d50572521a0dac6a305e60f520cdd36f228d046608c80cf267d046637d8105069e1c6433093a923f2066c37482310a82543429041058df603be0029180818f173c09d405babb207ac2ad824e804715fc280875300461b0c37a835700b62ebc0a380c71ac652fc14383c4818f008c37a866a80b7008c37a866b00461bd4361850100b616842e5822c80b70d5c3a994bf0e160a1c04a40238afe14042488753000a16ac0da80c70d921b4c01181050e961d1c7fa85dd05064af41ab83031ac619ac7e9908f1f0a432c8698f6d01de016c266800109f20b7c8ea8838820b14043a985a102324ad4116866b041604140ff8350820b14042bf85a102321d4c95a822d0cd6082c0da800506620f2c08284bd097648542318f7725560074a578de506a10416063857f0a02))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c3a881b883330e143718751037206dc0cc807500ee07ec0ff89dd151226b20ffc07500f21c646ae931a83f701d403b89d9151226820ccc1b700ea01e40cc89df14c626dca5187fd10d64c6c51b4199836e066404e92010ea21bd403a807900ee58ac17d8fc0836f1d440cc809d0dc601c403a807900ee07ecb158fc11b46369415f81b705221aac7678a1b269229ea0dbc0710dc606643a881fb00ea01e403b81b714c61a9c54541fb8122025c1c2857d18ba24b41af82c10b4a0dd41d080d8836f027436e807500f201dcb158da511aa531c8bf8a3d263629a20ccc751033e0e1437180bf905e1cca04cc099070a0a2204cc221105e06dc51885530b021d5c608837f033202fc2ed81fb03a64df40ff809883f716043ab85530bb60dfc51881fb25824d6400c8149013331cc14b809883f71aac03a807300ee3bc477c9101291a3bbc77f862b0c423bdc2218efc817f01c42c080be833330441bf86ab0b021d5c371807500e601dc74c85d729c207ec41681991de23be400a91011dfe3bbc3158d751ded06de41787570aa606dc0fd85810a0253847fa86e300ea01cc03b8c11105a06648988ef109ce00547c09182853f01cc03b87f8853301cc03b946c852f01cc03b890d11ee241ca5187fb045b1f643fc42218442092c1164289905e3042125c553003908b6116824b12d509b6ac9931a84a304bc4e6422d939a088403a8079000a29b411689ed29461ff4435824fa6362912116c2210b020e0c3ad807100e6351c417898d29da02143648cce84430884116824f127e08b4110824f139a04ac522424f849e094448b825100f207ac512425184a2048403c81eb134d094603c8075263621b43ff886910661d643718073025604bca51890711e21ebc9998910849f247c4d6812b145108b61108a8314be292c288801d0a6a01d403c8563020221b43ff94a3013e1bd4af2858714e22492110c221139a093c116896a849f273412789ed29461fec44e8251151e4cd4550425187061d5437281b8849f1d541bd839b1e12092c4b5817b008a4cf46d383750e92005411194b084972734116c12f1489088611081210dc61d541588b8b1292049c4d04221905e1b8c3aa8b8b0442089e4ab812b11e10886092812f122d06e64178ecc836f140495a416d87b62bec0958c9e829f3d940a68ea2827b15ec69d41158dc254c2072ce511cd9038614b8cb706e9035690d8c2e814748ac16c403380663f6c9e8404dac7e013488b8f0a80a341ec005404dac7e22fc88b87d9258e2f8201bc00b25bd00ae0d193da803b1d64189801c8047087483c401d845a00dca25844b08ba115c79e8051158201bc02691d1006e512c22b806f003a008c3ac86e30056028c1de83cd24be03e40f99183180e00545c582cf2b4619fa051c3830dea01bc9e181a52296074c8928c0723120064a22402b8706474411680372896112c22e84571e7a1bd400e805107de2b0403795e52a5606e41dd944507260e44134802b152e5262028c051289501a632b865d169501467d18121045a00dc560806f003a008c326845708ba112c3348069065a01440518537164a2f5459340a38de619347128f951e622f6c86e813d00e614ac29685b50d4a21f4440830b01c222e43b4869b0c4a4732028d5e917aa13d458b4037a89619a48e8944b0e0e193400e8023045a1b8c0288069014604841f780e5006e31fc06a8c4a81cb048462d80d5188500de051812100460074a25864d00d200dc07e8c4c806f08b48e880a3024204e400e83ef0046512c32687590bca097448a80e5111258e43028127080208c45b380371d060f341c940e584ba1fac43c83472cc210ca051c0a317aa028c1168023003a512c326806900a2039458b8b2504ba13d429b8f3d20cd039605191d1045a008c00e944b0c9a01a402887070dc60fbc0958ce701ab04e412e84f51f2a045483340a38146347c0958b4a814708b4011801d289619340348051047e028c5938b192bd214dc204812f1c4a3b4430595db11a1028e1168023003a512c3268069047e0f6c02883ef025633a464d813909ea089c7ca9099205e4dfc0a3834f057248d2034c101015e01a40958b4480d301a40958b4280d30b84aa34051804600749e6814700a208c403493cb17ca31cc09083db0382044a034c4e309c25592028c22d23a2008c00e93cd028e50bc132944b08860c7c1dd957b279500de01b934304c900de07286f70c721c3a015cf051e9614b4816401d845a1d64518801d0e5a1604015806900de2b0401b83f928963cf4225845d08ae028c8a3823f02420136509825d02723d647aa8f531dba299c7ab403780560074396804d058a0932015c01d1462008c3ac86f5152e00ac01b803127e238d4a95947b28b20f14231402b8eb2474437a91e514623cf454b801d0b0215e439886e3029e0484028945907ee073c015802f2c620cacaf28e6f073617142d180d907b2518c07a861106e2251c55b4051a3a22a5ca2580230eb208b437a91e5003a16045188f3d029e19342bc87310dc60c7c1e683bb05a654ac8c1957b0b86168c3408463202210043e280d504a60a241b881b7156d00de51885c30fc619a40188e3507ca118a00ec759003a17845b08507058a00dc12693f1070254bc163900f07b100de11080510eb208b48e8816d1462512c3838f3d063e) (q (ReplayFast.packedGroup 6 0x1e22086c6752a3e4ff206bc5e90d06195c4fa40bf824202fc0ef80471692024c5868037017e08c45aa838116561c5c33d82d701064b7c0bc8b1d266620cc9b040bf96aa024c586812107b60c041ab8ee724d62d4a01bcad1024208e409083eb006e011e96f8093161a1d6c2c081fd01ae011c58d8ad1011f04840498b0d07062d5438b8b2b0352023c0b0817b0ffe0d94089404781ae011c58e80bf16aa024c5868b4103422cac08681352d162d4a09ac1fd0b020e0c49888a510d6230a086cb411656143c0238093161a160458e875b16aa250420094cb0b0e24042ae886716a6211ca39853503d9035e5aa8b4f01262c340fe85810706011c58e929f0352020c0b08b2b000a2d040d084091476586a023c02d01262c345aa812112764b7c06b8ad1021a2d3c1178046821b024c58692df07061d6c93f40d7813a4a7a023c047022502fe05f917116aa1c5ca718120817f53d409040b5860a0702054c27d16a5024e04980a9169d024e05a809302f24b7a049c0b50cf62d540498b410e32048437089410342235438e8895101e24c45a988c7070e4c7450b8231048e05b421092de816b2d540908ad1016a3a3408940b595a20c540498b410e3204841d386e1017e1c7485f90f9101e1f743f483870502485c15b833d032602d205fc239024102d655d832b032d02a60498b410e320aea049c0b502421b840028b550e2e1c743f480a90602024c5a783a70daa0cac19e92df046200dc4878b1b1b4e349c10440b59656048404c80a9060200141d386308153024c5a7812116564b7c091812f026202a40bc8ad1204e2d52054c71b06b6024c5a78121163a2d540548ad10cf60e1495182e68167043435040a9805a1c6c09080050dc222f4423871d0ffe0f6c595832f0aae24ec1b293d3046a0e340b58b3723021e9ca2084030ec1024e2fe809300f301e4090409381262d5204cc12f1575024e2fe81210dc21c5c38e880f0fd21ffc96f8093022605b411880eb27b9024e002812123e6002a047c6df0e39021e4f9936129421da42b04079963a2d3c5aa8b2b047e3e9a03bcc5116ee021c5e64075a26e3dca039c3bd040900b6016807314661bb40164073918a01dc01680cf011e024c545817d10ca20c403c807300ea29a4002857b013101d603a8079268d026653d93331435024e38b94f90059023e01680cf118a1fdc0478987012614844b8897f294604bc4ba81351289024e46287e1046255844b8408f918a1f546b34077819600b6054809300ee25c403b802d0126049447b4077811e01dc1188239047601e415889b71cce1aac773825680ef0264016830f00e601dc15687db0f6a4c9c3e9917f00ea01e40808005135a4c6c4d040998dc20c540398077016500b6049802d044201cc03b894512a2255c36f8949013208e4059d1130d720a6204cc02d04422544049830f1289024e049802d013225744d6812f1451026603a807901324c6c2b1851114490266047882f00ee219c8b8809913421b84ab095eb046228dc7338a3d1d9e1aaa04cd17f0e321b7c46a40938126023c0168221000a25244cb8101264e078c3da89a1101a1b640594093844202fc04c80bf012620bc0478751016a1b8c110807500f24c9c0f187b10f6a45c44069561025e0ecc1d68231060a0e1ca9589d906fa286416c85670aca4e347d24093817e001404940bf805a089a05ac02d0e3602d44a486e12532528a05ac0b5000a024c08040b58152023c03a8077264e1eb48ef94a306c60e1c4d080b3a64e1edc443952b0b0e269c29b9322815300b41108951132e026609789f6812704bc057408f948a00b4128896a805b00b403c807501261f4c8bf808f049e29b2047c005011d024e0168093131a088414f8a0a8127023c002802d14da024c434889d154200b40c5869f011e4cd454786e502d1024e016807500f2093a047c02d139a00b4541808f131a00b4370807900ee2a8438b94c7151e05e49a48a1e811f00b41108a0b00e601dc926822d0fc900b61108099005901c68508ff10752421a016c02d001600b4371818b015202d4059807100ea01dc37a8751017e58a406b80932a56559412a8edf1f8a4a845e88ffb1f423f242478fc30aae16c42cb80af0202200c095808e8127035c05f9629005a1d4437a86e300ea01dc0cc819d23063ef45e8868100ea01dc6cf8edf00e206dc2d3964b28ba20b40498fa101b24c2494382f70d5635d47d68fbb1f7e0ea431393ef140d06de65d833b2271067603a807701ae00b405f81991dbe3f247e187451f8e0764b1480710b5215f40ce83fd0126036417a86971f75067603b80751f8e4adc7d68ccd0d5635d43158fbe83331d4437a825481af02fc4e2952b28f607441d240bf805a1d4437a807500f201dc05f82551f8102fe01680d70ea21b8c0ce819f017d035e3a886f500f201cc03b82551e3900b603c807300ee06640db81fb01ae06e478e8ef92a5651ec84e802d054106e6b1480d7036e066437181b91dbe1bd49b7952b0506500a0dcc0d703f606dca56956481af07ec0db819900ea01cc03b80d703a6076477c8ef1295a460a06bc1b703f6066466986f50dc63be43f9938b291200b436b85a900e601e403b8f1d01ae13bc27585f903721aaa0fdd427036e58ac0cc8073036e01e403b8f1d1df20db45f341b99e5a098478b41b7870a) (ReplayFast.packedGroup 6 0x48e496441b795723022088c23927b103f605b8c751796163205fcc75019e31bca868c712aee095a05bc6e30dea1d4405b89af18aa1b7c05f8c37003a14d42a9812123ca3184080850d0272076447c80fd18de06dc62384f5067e161cab2952b2bca30940ef83bd076a274432b840d16da044463841df89ea3e5c22d942f279a3ff47a041b782423154887925a81fb02fc61b801d03b2154c080812118c204e462a87510dea479432e80fd188e06dc1888bc326de049c5b641d98cce1c340da8c70836f040400e8535135e1d4437a88f91eea0eec791874b180e258c0e9923503c206ac5b640bf8ea21bd41d38bf70cce31c40558256816f1d4437a80bf074e02dc0db90f71a1d06de09583a70ea21bd405b90f7167502fe37087510dea1b8c05f81d9003a2c844908b2d0a1a1bcc19681df11f206dc59f8717025e2ac41c190a5081a044459d959129f5044637a86e3286e044421d872d0cf65a2c7239268836f00740ef8b21165a14342a98b390a6a1bd459e8f3d0cae09f412e8ac91bc228d459d90e1022606dc88782df1625077e333870d036a2cf20eccb03017f02fc0958d00817f1d4437a812b1982479405f801d027219a40ec8f3d1a22195c53e41d98cd2546c088867b293e2fc20dbc6ad036e04ac55841b7964204945c841b59e7a04ca0acc1e32ad9013e4918381009e55248a88e130eb600042aa91812ace5142027c06f12460e04027872d0cfa06bc17692de809f01bc0db831d009e06d418d892303b2116c0ef815926e204ac0f641599ff2056486741ed8cc259ba0efc923024200dc1768a43228e198411f902883b301bc0db831d224a06d449181d9006e077c17641d980de06dc18e9125009e06d449181d903bf3d0ca5f41d992460bb40ec9029216a314411f8cfa83b3248c17681b9a6e204acb3741b78702482c16c41b5863a4544027943a834f069c4cc41a184ae08fc6b240a18702043200dc6f90dea2d4c32b86cb0d861b3c366835302661a8c17c829b292a007c53a82632a52030c00d80a1033a42a48fa90d4833b3dbc33540a98dea1be4054419984fa2d8a0cbc27d1809061e13e8c0e830b1c6437088db10d648640b0837302df09f45e9416d8dea4d2c2d586f916a637fc0b68b7f146a2ec47b5816882db1bd46ff934b0b561be45a9812f193e28d4a9c8d2310ce05a48b894f481c31bd47e886f916a603840808c5102da30ba070c6f51fa21be45a9816b01c204bc5d6816d16fd03867e880af0cae327c38d80e082db1c6c32b80e082d72e340978cec826b0dac080410d8dea0d5c02141038d06031e12b827d1839010e0218019000a1d5437c81b500020f5c1ea86f50d86031c3998679026a0bb4330860d28a1031e37a80ff0df21b9c36780c706460bc4a43825d16a632c473e40c78dea1be4063825d040d031e2bd87550dea1be4367825d16a60bb4118820127b21be437a8fd10af600143aa81011362313438d810c80871d5437c81b507ae1bd43358d6324524e8a00cc7550df206d41eb86f52452040c3aa86f9036a1bd409a875500863da41ea86f907ae07dc91481fd01fe06d41768e9b24be00640b580c7023229e20b5c0ff0df20c8c92291a705ee122c21b874d023244bc2e58d2480871d5437c81b507aa0c1437a86e70086161c3a68681026a19849d0413582662d4a021c75507ae076c1ea86f9036a010c37386f5026a04cc37a86f916a605ac0d88ed518e105ae37c86f516a61b9c0b59075182505ae76a853d1802302a09ac1b5026605ac5a94043808604d40ed86f90dce04cc0b5cd330cc204648ae41358086076c37c8135139604cc6a241358086033c0ed87550df23b540b581351aad05ae0ed80431daa04043aa86e70d961b3c0b5914104621f5a0b5c64d01ae08c4100809f0232445206bcf6f0a41010e3aa86f50df21b2c5a981350cf6010c0f98555006e051c8c5925f0a8d010e37a86f90eaa2d4c09a867b02d605f418d82a301fe035c0b491db0c1e010c933912d1f05010e3aa86f51d8a385c021906d214d010e8598f292176432497880430932406a0b5c0010df21b2c309816d1c2e05bc39f816a82db44b41f6816ba1a6188c85d41358dea1be46b1866b026a434c70b912c82d31b2c0be8f6f0b0904d637a86f91ac619ac869873f02dd043627a93fb14aa1a04182874d126a0f4a070c4f522c629849fd40d79d3a01aa05fcd0f0cba57acb0087e50d6a41fa047c71b281501e6af2918906f63a1a023c38302e606a200cc187030a00640704037a5be01e45aa804700163d1c089812101262c341c1803708da2cac5a487170dc20e5c544886b02c2023c2c180bf1682156406b81db2ae9035e090804716aa01e400581131e8e2d2454480370dc21c5c2368093161a0e0c0b0808f0b0602fc5a08559072e220c8c085b8817f15cc8c08dfa811f04840238b5500f22b445a480370e2e1b8458e81a10afa023c8c094da80f3024c586803700f205e40d08755163502661ed8ea527f622b413b86a080f301e401b846d2136076c65f84f1008e2d245aa871702421b848c09392806f02fc01b8b2b024202640908b55050204345a7817901ad04364e9931e81af2d54140804716922c74ae880d716a604d433a810d114a197441a8b4f114619ec9cf413581262c344a086810eaa592437c835705f24104877821b0bf2))) (q (ReplayFast.packedGroup 6 0x2b6a9583bd1246114c00e4061aaca0074a9583bd12464ec41dc947b004e391437a86e30eaa0994035845f015a40e427686690416114caf3820300c21cb40d1857d01fa0b5402e40618002248c22c86e30e6619fc1519223029e435c1378c151d62393475782cb00c238e2056d56528f6009c0628690804f009c056952a804f1bd43aa8027015a1d22013d649004e470c01486f51e461b8c00f9063003a46a4a6185cb0b0e14d472281db0d1a1d1498481ef1eee03e4167821b036202e47d1894a81730b3c1454027803a172c2c396491c8a1bd40ed80ad230655ec5f28f7701724c2479181ef01f23fdc4c9870d004e50dc83b953f087619ec14e8d2f24062a941888ef5050a044c175802116f1009e29a80270462480c8a3865d200e224444988830fd216e409a40b992b2264a056c3bd1325026e0e38ed28127062c60a8001049a0a8c9ba80932b8209bc79240939d463c7c0a788d080f302e4509405d849a3052028d183005b0ef40eb402b819e014400c817d015a198411886ed02321bf446287e1033900660498019019e014411885210136124433d8381140a046401580790eaa1b942fe82a901ae463c20e86d113ca117c22588f52cbe041c107927306364a141dd8001217242c402e83e1009200b2049c7d72d2500ae08c802b01e20e740288111242208c41e083bb070e00641c086fb012606940db8161060222a40904093819e01440be80ef0b0a03c401587550222198400c823100f2524c1ce921107820eec1cf950d083a003403586ed19723bcc0494111819e01440788079003200ac1cf867b070228148088217039e044437d855508c50446067841d0a4100ae0788019019e01440be83810cf600ac290927305b212dc088419d8cc2558495f402b8df61d5402883812496033c028824701e201e400c817d0eaa0ef40ce802b05f6514a0cec01901e201440678247070219ec1cf839d20ba0b548a28f7681e3014403c8755019e05f407786fb24ae0d5c8b04093897a11b437f88c50fc204d415395e3174501e63308119257e033c02886cb02321be41848092803301441c080ef0df60e6c03c83570031024e37d8521033a450203cc0cf00a20e6c3aa83810cf603bcaf2918900f251ac0e986d3250a0dd410381f10555014604980cf00a2447c0784093819e014488f825280a3024c07780508127033c29080930016033c129c28f0eaa0e6c3a495e50dca0dec077825281270a3c3aa839b0e92579406786e506f603bc049825384a631a2147c1190dce570c37c80ef0e321c5c299907304fa3542021c3cd00850a263a584ef0e91084e17b8be8841b3e1cb24839b296a3a741069682820b404418e8104819f033c077880b203104162d1903881df03bc0678105195905fe2d3817f2a8904161cd821306f61bec1ab810d20e103c680c871b0e2e49d2077c0f10eaa1b940828b8b0cc21bec077860d000a155437d92f6820b041442286612c25045e08b8b67024e310a078c521083a1b94290857b0eaa19e437d80ef0c321b4436585f70be60a3c14480f10e963fdc91385210cf2186436587550be617dc5678a7881e334ec1df83b71d4e3ba460a80f1215d0a260028554836306c455980ae85071bbc4b2407188e601c2130cc67166604ac68342518dc23b3a127c24f01965944665424f998a093c0678cca849f093c66386672c79093e6628bd5186508d637981390fd6213c8c3964d0a6108b62c4833e844f3e8c9aa812084430974633421b953252dc09591dc827715fc09d42078492529429042058c6e1d22016c02d237508060168a1483ff00b48e341fb805a1d7a0fbc02d0eb902ee01680ba83db00b43c241d9805a1d820dbd29122e9026637084f5013105a6a4a83f482234e6482e40fd9d3e56a415040dd9e02408205bc01d1d85024e1cd8755059a07b2006c09301ba032c0068051994e4062006c0fd016e0e6c006916b2b6e2e9c0978d12801b02dc1c0800d00a21b3ca47811102d245140e04169819e1be415c81691a9655dc6a641118d9e523c63d86f907361d54348874d1d0e501a028c05107361d5492b81c080a30e6c3aa87490d0219841c7400d87363acc1c0875500a257943a48ccf09de410c006964903de2c040e9931505d90036af2839b0eaa1d24277800c80a30e6c75980cf00a21d5436786cb0df2523c8a9884302320a0463d8177160203140888d4d265a352a088cc87080d037604980fd016e2f2c08895fb1aaa06dc654832d01ba1b3c37386f9291e2d4c14085e92c4e22846ff889881bb07dc1cd81d900a235246aa875514de57943a48ccf0b0e1a04277904319ea13d405a888b03f63c8c7508a9329f603746a741fb8eaa0e6c67940b590fa22b42dd81db016a1a820fbc39b22d607660ec8ba8836f02dc07e95fb1aaa0f6c1188bcb117a22343d9823f16a65a546a74111816e024c07e8d55022227ec6a741119aaa335c08880ab16a5044633d95fb14de199498e8a17251a34541188319025e0f6c9e38ba919520e1c210409381fa02dc08881b719ae024c0958d14836f032c088c0fd016e04440db41d9825e3452088c1d90cc207dc88f811083ef24e417641ed86f64acc0fe8581199252f4934411182222d740978bf083bf195cb2b41d9981e0c440c38b531aaa354c654835724d506de0db8d4f0cba4ffc6aa41b7836e) (q (ReplayFast.packedGroup 6 0x1da4a724075804e348c4918667004e348c0da8d1e80d702ac6904061804e348c05792d30a6a018464c871b1366339c035819b17e901ae7ef8c5880c3341459280271a461d443718c59015e4b4c0288b950f5e554c1aa833e80871c5c03080431a41018654c801d0e2e438412b800b17321b840928b290e2e1454113949f112e08c456287b305222c9a028c1251649010e32e82570dba010c3f287e9111e1c7435a958e808757ac12b402b82024a9404f40198056006437a802d804e006e095803680331bd401382570036320c37c8b530032001463a802d0c9e1a0c0288f9d07fe2f32016c0270036006400286f52bf637fc37c8b530ea63f4437386c30086320c63a82571882280c0749633179a01442bf867d143200b2028d5c913063142021c02716a6010c00295fb2835006e00c80050dea57ec37c8b5300a2018400d806b179a3e740558c4080d7006437a80051bfe1be45a985e91fa21b9c03c401b8ea61bd460e82cd1f3a006a030c05100321bd4015875300c2095c60e82cd29e1018637a8019000a37fc37c8b531fa21b9c0308c752c823142030c5e9000a57ec03c40518032001437a95fb0df22d4c7e880a918ea280c12b806100a23142030c5e9000a52040558c41223e0dec5bb80d527ea30ba028c961032100ae37a86f90056009c5a98c5f04fa2fea015c027003200ac00286f90dea2d4c68a8051027633b4b208d2880a300643a9802b059a006a015c6f50df2009c5a98c5f17aa348a013c02b0195006601380190195013600f81c0808b007c9ad40438bca17a46b2402dac0630ba013c6f50df22d4c0138657005a2f341888043115e040c34e404384522d4a016c6f5004e1be45a9810118be31ac0168fd10dce010c617871b008a320c0268c51261e31043aa805116364ce463a4051804e1bd47e886f916a600b40218c2f0e3601349878c410eaa038445e83870fde10a2026c6f5004e1b9c37c8b53020231ac62f8043008a320c20e86f502f22ddc37c8b5304ba31ac36586c321be52540008353027a02fc06a8589207d011661783330e3606fa021c6f50df22d4c12b80ab00d63102013c6f50df22d4c016802700a2013469b827d182e010c67b8061013e01d46b080450d0617a479f8d4880871bd40bc804280c31bd469b86f916a609f460b867b0a1a1b2c38d83db2a124d4a026c0510dea1be45a98fd100c201340cb812f0332024c0b788d5050617a406340938dea1be45a981970d9e0d6c022837f030e162404983532c7e0c840c287432119024e1ad86f50df22d4c0cb86cf07360612026c061009a014437a86f916a6024c0b584f526c21da432b89f9176d024e0138061009a014437a86f916a600b47e886e70126027434185e9045633c464886570a1a505204ec18b05461bd437c8b530d9a027458d873517be11b432b8cff09ea350caae89b311b629544d5812b0b2220d418c840b255a127204ec6f519fe1bd46a193390019024e030804d0dea1be45a9802d1fa21b9c36780451bfe024c6a18cff1aaa195c27a85892c5a1a940b0831922a63382049c5e900f30cb445c88970f65018637a8717176e018402295fa80c31bd4a5d404d80a2009c37a86f916a60134030812f0332447c1a9963f1239018637a817900ea52ea026c051004e1bd437c8b531fa2018409781990016447c026885d028647d445681de80c3009c3618179003604f403a816c80a31bd437c8b531fa21b9c36180af0cae0cb412e827d17f634a438b86830bd202ac11588b7049e33b409e8dfe808704bc5d640278dea3f440218051004e1bd437c8b5304ba34f46ad86c30cae09f43358c1b00c2353c2c480750f5e027439a829b20dd01d600d806b87360282030c6c3008a04f400d40278dea3f4402180510df22d4c67d827d18360df4030800d008a009c00d4061ac823592028c6f50df22d4c3738caf04ba195c17781a107b5010e37a86f917aa2d4a016c6f502321be45a98fd101be1c5c17140278736043200fc01f03fa003c01592de80430e6c3aa95e504461d2200fc00f07360dec3aa801f2bca0084a99839b0eaa0dec0078cd4803f003c1cd837b0eaa007c11187490043010c679401f873654cc1bd875519a9003e0ed87550dc6007437a8e45001e0dec1cd90ef2bca0b4c8c183cd0e1a172c7fb918904463c240e687a900ea44dc079811b003e0d1401390e12b9a17cca1b89270c2e54fc1189203154a1c5c1138021293e045a013c6f521de579400e8ff70736460c340870d0a6a054c1518a0d228e197474b80150e6e22d47194015829a0d240ba400f803a00b42e580271c8a1bd43aa800f03ae01441de932b180e44dc58d85cb0b0e14d40ed821b002a0404057812b07bd00562dc894b10fe1b7c370888d04ae1ecc62d400f8dea009c03083bd23061b8c00e957b001e00b42e58e45180e1c340358f3d002a497c0188e3517ca119200ac6f51e4600742e58e450dc61d544cc80f900de411c00a834d17150186013801d1e7a00b42e589230c9a0184000844708be116437a806b1e46579c3718755182a09341c083d5029e1d14137809300f10186099827f16a22d1459380b9169500b6013801d0dc61d54a95947b27620ef4491864d08b20184132845f015a00b4105923b228a58a460a813304fe09349ba8b8516a22d1459380b9ac222c62016c02d2a55) (ReplayFast.packedGroup 6 0x37646ef80011b8e00e41ac815b02ae05346ed8dab1b2e114c22383bd0292374c6ea8dd11bba132c78c81c5277900e66ef861d0072374cac4876f103a3c646ea86350d2e378a01cc43d1bea37546eb923d104a1ddc6d040358046005c00186e50dc600e4126821f244a0a8c982803500aa00f46fe8d771b92363c6fb805725e21264702901b1c6637e40ad84471c0100f601c821f260a015401a86e5049a0a8c91280290046005c371803d04f609bc6ec8d8d1ba6377c9788499203638cc6ea815b0d2e18d42238e28807b005c01c9225043e4c1402a80350dca0934151802900461b8c6c18d731ad235f402b869725e212646c38d89203618d46c04039804600c60188039009635ba01cc275068100c60018d77007236ca014c02300061b94371866b1ac600f46c3402380061b9437180230cd6358c1338d871c0a01ec00186e50e561c9c10e804e804700ec0148017006200a402480230076005c372824d007e18dc03d403f8dca093401f4049807600a400b86390c7e389c34b8e2a804700ec0148017004600c66c38d830c6e1a5c6c44023807600a400b80231c3a387c31b86971c41008e01d8029002e008c31b8465006201ea011c2a30076187400b86e5009201b403f8e1b1e32207c3bd92f104ea364c0118dc480ff1a5c01d406d8dc60d5c7064049806200fe01f82751b7500fe34b82751b8900ee00180c11be100a600180291aee005c6fe864d0d26381c31f8465000600c401d402984f600a2018c0551c9d00a600b86991b05005e0148031002e000c13d803b84f236ca014c017000635dc01882771add005e00b84590125005e361871f002e138c2708746802f00c400b80a31b79005e0148031002e000c10a800304ea00e61358dc8802f00c401c8029007600fc04e844f002e012411291c480930bfc22780030e561c9c16880490ede033c76d80030e521b94371872704ea36b40e58f7713ce02b404a4049889e207403680491bce37a43b183e11bd610b426c87451bd901b66dc8db707c21d8c2168dbf09b21d146e24049903a0164001821104ea37e46fb83e1085e07dc29481070282366201fc0290062000c01f403b805200c4001803b007f110c01f403b8076119c0188dc10c3a00e400187290d861cac55185011ae23a9c0d3806d0e8a433201dc61d009100a60188d6f000635dc1a080311ade000c372872b0dc61c9c01d85011af20be4168802906a500ee0188d6f1546361201cc03b007211646c340398076000c03f8459007101fe01d803108b2370201dc0310076033a025c26f1b6100ee02580030d861c7c01d8d771b0e09a41028d72807701fc00180a1000600ec22780388077012c03f80a30006119c01d82751bed00ee01d861d00060f8413a826b1b9218dc70384d9085a20943bb8edb1b5a2a8c55785cd0a46380a051c0031b0a09d470040a184ea37e203fc031088601fa04ecdc1000600e2025c0310006012c024c6e50dc619aa00bc0171afa01246b74093806201fe001804a80f709d46e0406d986238ea02bc00304e609c46bb404fa756093201ece0504de377a018c0c1007a382402a80030dca1cac393824d00624c1421284b3014500f600186e50dc637c46bc803d1c2a19ac22184590c3a382c707804f04de0002027c0031be2039c5358e1909b2056c526403d800609ec6f8402996ae279a00bc03d007636da001c003002e01fc014807b27ee4f82001c0a10126000c0278057031603fc371921306b22a4410492531c3201b46c88ed91c5e09ac903800080db1b8c1ac864d0dca01b4707815b006e0484468933f04722602036c5ab088e116422985cb27be38340368e08809f1b8c1e6804e80af1ca439586e30e4e454422b845f0896117403781ad098a4dfc6ca8057013a0f3484a8e0e813b1b8c1ac954f1c62558c70740578dca1cac3718727006e02c4176805705ad024e394872b0142024c03781ae81271b8c1ab86e301aa032a03cc35722e9013e0fe90951c85000e00180c10125000e04e9213000607cc0504003813a484c371803701521cac38f80030182013c1eb81d500f103063718356813b1b8c01b80a90dca03044f3809d064e031c1ab804f01ab36bc0ab8d78818f1b8c01b86e5018d0306371803701521b9404e83270182031e1e681b91c290306054809d01b21b8c01b87290e3e030429a8b610a91030605487290e5603640609211035e0282060c7290dca1c7c3718dc11b7a358c2aa843525ae52a2054c6e30dca030406280fb01fe031c18e80a9004e00dc4f38da902ae35ba067c6e306ae36d2063c0ff01f61b8c06380cb804e00da063c6e306b236bc0ab8a90817f191c6b140938cc23852001c6e50d8a1b0c3719235248a0c8c04980031ac502e6293834a815b08dc17640a98dca4fc4808824c80f301e46cd40a18dca1b8ca5f409d8d861c7c17a8a2e81271b94371927880f335e40a88dae80eb197467e406b85023b3a030c38324fd01462f482828087010c0138d2300a2093c518806b1a3d014602180270496348a021c0431a3e09740138d231e7a01d43a880190cae2c941a8801d0e1a0e546824043815e009c69187510dc6316496980190cce0c4c6bf853500a22e54021949f17ea0a1c67380611932026475280790d2a5992030c0271a461d443338d7f06260064af2858700c101e646d88bf1106)))) (q (q (ReplayFast.packedGroup 6 0xfc0a7814d02b2040201fc14d0006065c01f819927d6201c07e871b11aa477c06a816725a103f67718100807f021c00181970e3600fc45e88bf27d6211c446876910fa06e406a8101003203bca8a868127fa095c08280fd01aa19ec06041058f6608ba077c0d50202161c138403f810e06e40018197029a059c01f818b0032095c1c087550006065c10184732c3621a4436889d0ffe24c41178f8702ba04141ec838706c100fe00181970e3623548bf803e810f000c0cb871b029a23548bf80870eaa028c01e818b0032059c9d785870e960e1c00240878006065c043814d27d6201c0808ee30331021e00181970e36053406a80ef02ce0664043871c841b155c2c242078aae122a0fbc5570fe500362b8800c83e715cc00641c18aea00320c7c577001905fe242800c82f7169c00641638b4a0032096c17b001903ce2be800c81db15e400640e986fa0eaa023c1f3008d02d60b182d2815302dca13401f8cde333a002c71b2535000e1be8533000a02a4080801f000606640c580b5029a078cacd9432816b00149a6801f803e0032055c4011765007e0c58fd106fa00140548101039a0d740dd814d01da21f4a759678800b02ac0e680050202007c01b81b90316088c4d540ab8372001408084f5003e5084299801b040611b4239800d06ba03cc0cc8ec7029a1304a55850b0b0e073419f80ca8083078c0124005803e00dc0dc801b000a0034020822f01d21a0c18b818a808306e400d8005001a11cc00f8037132a006c00f81b9000a0034a109517039a161c92e401f8372006c055822f003e1a0405a8101000a0104a8b800d22fe07342c3944c816b02ac117801f0d0206e42d5867b04f21be400481990be619ec1018807115a07dc183864d251a395479d86432356108200fc01f112a01062998040803f02ac117867b037214cc00d837d003e0404002809d041a3e1c006848b0332081c7e8847321fe0d4c8c88281210e0e1c909818e803f02ac11786f90372080c27a827b0eaa007c1cd95e503820a242c39011016a05fc432812c84f706e427a85ab015608bc33d82070d4222b413cc7f5018107de0cc8ee3029903060e6818b06ba07da055c1b900361a0c2f4867b06fa02acb20822b03320034060810084ef43940e641f7a73e5102043c7ff25a100ee0cb871b0036021c3408683045e1be401d87550e920e1c19990fb23be01067e888d48077021c00d86870d0a0a8c11381970e36040424881f703320c547e8871d21f227cc4078041274a056490b838d03d200ea043c2a3044e006c0cb871b1fa2062c18889a5010e00dc0dc867921f24c4c98b82310c9a3954117427589ea06e2138c35d27c5009e013810084d71b8442e88071dc6082a079c37b0eaa05fc1cd801f01e60f62134c06f08aa116c25e42678a1a0732054c67d0151098e88b81b084a702bc12795510285091e0e7944d034d009e013956a81ff009c07f4037804e00da01fc027007d008e013802280ef009c03b412d804e04b2033c02700cd02260138088846f009c94e422f804e2d4a114c027241d089e0138d34844b009c9314223804e572210fc0271abd087601396248437009cb3a4217804e544210ac0272975083e01392de8417009c5284209804e34b2103c0270a0908160138a208407009c4e741f7804e27220f7c02712cd07b60138a8483bf009c68541d5804e328a0e7c0271a6d07360138c6a8397009c64541c7804e336a0e2c02719d906fe0138bec8373009c62841b7804e33c20d8c0271979069e0138cf68347009c50e41a1804e2e320cec0271759066e0138b628333009c6204197804e30ba0c5c02718bd061e0138bfa830b009c60b4175804e2f820b7c027131d05b60138c9082d7009c5e94165804e327a0adc02716fd054e0138c04829f009c5e6414d804e2dda0a4c0271749050e0138b9a8283009c520413d804e08bca83803682770d5c022411b9c6e231a00dc02704ae006c6944119804e522c0b28d42822f19e420d818881172b1c006403b8076022a088c2f904c61a8ca5e410d86fe53248ac40c7818e0032083c56f0019040e186884881ff52ec5e68d3516ee31441888ee480db01b4125876480db160403682c9253d03f6330865d006d03ee1cd8e76806f00dc641812b1a4503e637088d481e71d54808810d051103c6a108bff192a5572077c67d0afe01b205bc553016d039e37088b081c3010c4a38b2681bf30d457f824e81af47b411880ea81ab00140064003800604f2067c00305f9031e0018b8a8183000cb4040858006021205fc00315c902b600191668153000cb2140a3800634ea050c0030f5d027600192828127000c143407f800620b203dc00322b501b6001901280b3000c82440578006507202ac0032291013e00187328097000c36b404985d62dec0958b64807f04045bb8c2f05ca31aa01ec57b001900ee3bd81ec807308d43ef4035803243ba018c67b005341dc00e4023864258fc1a98f1e800703040014017815e2acc08040038046383400b86e300063854225845f08ae382c7078e09004e00dc533806f1b21000e0018df100461a647064023802e1b9436286c30dc611742228e15017e005c22e8e15000637c470982771b69005e01a80290046005c018803b007203046bc40398e4e000c39586e5049a0b54a4c861d0dc60164abf827b04de) (q (ReplayFast.packedGroup 6 0x2a1c079821b2be9004e08b81968007006c00186e10026013418d801f045e5504367806b291d007e001801f008a013418e839b016a1c5c37c811900124d743409309113a074c0bd8e77050243fc1114013803e000c00d801301aa088c013804108da007c00186e10e2e22fc44e826b11c624c40a195b50802102411782312d1600da020c717003e035401380030dc2236c441801904d6082c27a8143023656d41188065020e01040c7406580060cb400f81430e2e1b8446d884b0a1649840a489e9045e56bca2080f108024d02020c37d0e5a1c8c19a874b060a0db416840138006007c00d8013008211cc1114041803e000c3708717117e2274106837d00ca00dc543822300821a0439d867121fe1aec14095811519010638b801f004e000c37080410b0e22fc44e801906fa1d3c1c383a104a609b40b0808b21fe0644140822f06ee199405f408b8e2e000c37088db106a022c200849b0b5a2eca045c67b01150246341822e80831c5c46d886b25b6009c1278041028501962fe80908027007c00186e10036004c33d8037044611cc4ca875300321d1c104806480270df4009809c82831d4c00c87470412591a09ac03d0145042685b90c91efe488c26b81c30a5a042412d81fe801b0704a2e800c823f5a2c11740138afe004a01dc243007504663aa87470d1a40e2088c6f9045d03f60a7835b00761c6c7e8801b00f2066438e87ff214503060c58fd111b6220c248801901de05bc1ae9597006e03040a793a5144e585a060c49102de3f4445e88470cf603040ac94cc817b006c23982031fa2235438e8895101e24c4117801901fa007c042800b017a522c83283a11e3503f63e6819681db06640a680fd0b0e0102009cfd1005603b400981b9033203f410485870221004e0768013023200da009c02b0026047c09781a0823f004c20480ed0e323f4445f888f1066006c23995d509361a4c192401381da1c647e8802b0e621cb40a1824f0282071446a818126aa22fc44a823704620914419811f003651a42f3847328020acc140840500260b5a08cc7192b6a08c47e888d5112a1cb400d8135038a11cc4988118826b0cb428792610231046e0ce858713d216d208bc15b025e0592015c58101e61c647e8871d101e22fc3b48723003204d4015824f023602ba015c0f30e32045c7e888d522fe00ac0ae41738a3e24f44f041358b0203cc38c8fd111aa45fc015811702ba04d20b7c275020104d627a80ae822f03cc38c8fd10e3a1fa439680850b061cc439181b902da06c41ed82310032045c17383870e921a0442680e7006e195c08cd31d045d045e2c181b90e5a02140b6822907b500ae391858700321d2c1c38fd10b0203cc38c872d010a1cc401581170b12071c04f82e70201045e07987190e5a021439881cd03aa0b9c06f402b8e321c743f488d523be045c2c481c7005604d40c282a5222d045e0e680df02a60c549e34111a216006a086c37f1a8e162c041812d01e606b2040c081038102b605680c8817b07d40b98a4e815b02b407c801f0cfd02b605680bc81f31c8400f813c80e3469c08b4053803e014c0df837f019205dca40809480a7014c1178491003e05dc0ba80c90b0205bc18c8321029e02541a98df3021a058409680f9278e45fc1c387531f0e1be408c9465125e081c038410d86fe04340c48337022239ac8e2837483130ddc17c81118cca4ba2029c61d02ee0974088805282ef0ad406440e98a2208b2064c01f0015021600f837f010a002a05ec01f0129025e46d886b04ed007e00d8003003e02464fd8036806753a40db401f8cf600cc02a80f30032007caf2403386a603241bf867b0006006c019923f05a20a04b4a8251045d00ce064837f0cf600cc0bb82d8806719ec019801f019203a41bf80bd012e024406c817307463f6420c818882ef0dfc33d80c90066007c07491d7052a05e410380bd010a000c00d830527960654102838706e607c40bb86cb080d0816370871704c64f1c2398953038d07c633d874f263a3a820cac29501920dfc019801f017a1b4c19c840681d30dfc04280c3129a0e8416880e905ee1b3c3a740c98006006c1189614817b19ec03e80bd019243f4aa28326803f0dfc33d801f0802161c04280030dc2006c0bc8195038a085c5d941958e2e11cc9ca88e3015d007e00d801f0cf6000c50b8195045d007e1bf867b010a006c00f808b8d06285c117403386fe04b40798a870066058c0bd873d1d660dd414980d9012206b2019c0f3025a0dfc138808b001a020436883fb0065065634187171316064200fc17900061c5c00f822f0cae039c0d88755073601340b3801905ee4a1200fc01f0be605e410280030dc219ec326928d032a07c464b8fdb02ee09e200fc6f90be605e4102800306fe1c5c07381b10eaa002400f80210d1a0ce419b863d02e2101a13cc37f0e2e0dcc13c86f9009509e61c381790d9a007c0d8831904c500ce33d8033173a58d430c4271825a03cc0f941718732074c0b88cc906e9088e0d0812f0389059e00c874880db01b47e8803e82bb240400d407980f202dc10740498092044a0acc657045d01e60fe8581070606a494f824b26fe01bc03c80ca809f062c11c8186800f0f7402780f50592001a082c18b293e061a07ec03f029e03f408293a501fa0e1c00c948a820b1c6406a40fd8a66) (ReplayFast.packedGroup 6 0x76c015814311aa477c45f876900261d540c688df070e059c34086a1060a0f641c08104804b00cc013802b0286008c001871b0082088c1978fd1117a1fbc00c80130eaa1d2c1c386f3000a063405c80248067009c01581430046000c38d82231fa223548ef801900261d544d9955d0b0e1d2c1c383688057008c001871b0b560104013822309ea0cbc7e8885d10fa22f4423801900261d54ad7812f006e046c3a3874b0d020e1c00d805127a6066a013cfd100061c6c42e887d117a1fbc45f876900260e0c02080cb004e00ac0dc40278196000c013812b009e0f6a013c01b0046010400987550b56009c0dc816f0316526cafa80c70cf600dc9b892fc804f008c0208fd100261d54001871b0b5623548bf88bd108e45c475288512bd608f41ed80370466518407982090b12157c872944d021611e40d182190066009c0fd896d0bd24f5440f8f188083004c0228fd100461d54001871b03be07340db84f5117a45c400d8a2b113a20cc8f6812f0462052402080c70cf657ac01b4051804613d433d801300061c6c7e88ea5115a0e0400c875506b64fec350864d060a4a3417d8f6b05a1011600181cd1fbe054a015c0230a7e004c3aa85ab000605bc28d93e303b6161c1999187070e2612013c1c5043251040db40138026000c38d8fd10e3a203c0d887cd0005004e013802309ea000c2d5871b1fa223548bf80510026077c90c933905ca487c0b089e903b600aa009c0030e363f4401188bd22e2004c8f68231004e13d445f889d10660112028c0030e363f4401188bd22e2004c8f68231004e13d445f889d1066093c022c01b0083126c2398401081224c408f8036804f000c009871b00463f4446a88bd108e45c4020824f23da08c406f95af0a6e510401b8401004d0106001871b00463f4438e880f008201147718142808b010400180130e363f44011871d101e23548ef88bd22e222fc4198051008a4a94140805303c607a40ee81ef23da040c9e393a50262048c2ff823104220c1411287a70f56470416781d90fa202ec041828d08ea4cca029c0030e363f441f980458082008c27a801300061c6c7e885ab00890146001871b0026008c02084f51fa216ac46a91df11be0116022955d025e27a2022c38700061c6c01185ab1fa2236c44188bf0ed200640f183a9023602ca020c02309ea004c001871b1fa2236c44188d523be22fc3b48833003201042c393e3004a076c022851f02e612840b0808311be3f3471b404580063f44011871b0082161c01281db09ea004c46a91df117e1da441980190056058446f8a891c6e0ea47e686a10106006c3369332805700ac001871b1fa2008c45f876900324ddc0d481870e4a043a020c02b004613d4001871b1fa21c7440788bf0ed220cc00c8041008a05840f9846d2666020c0d281ad03b61c9471b83ac808b000c38d8fd1004622f48b8801323da08c446a91df117e1da400c88df15120e1c71b82810e9e1a04b0b86a1030e0c14a8940418056008c27a8003002616ac38d8fd111aa477c45e9171117e1da4419801923da08c4020816111be2a241c38e3705021d3c34096170d420c141d4951314925572020c71b03e611b499988e30106147ca6d81a48027000c38d80230b5606e40cc818b0026099c06040138026000c38d80231fa2025a009c1b908da004c239801a8027000c38d80230b563f44009802b033206e446d888301de03042858106804f5a2c00d8051045d008e02080790082009c02280030036069c029822f039e1d5434185e9015e19ec011832f0dc21c6c28686ef113222840c880c7025e0672029c027008a0104b2486f903da05f433d80030046006c1ad80af263a199411891a9237e47b49c8812f0fbe06748bf80f3075e529c12340458006009c0208023003601d401b4041804e010400d8045006e5084001805301aa11cc38d88d5064a45fc340814080a7000c03a81b8808b1d4c1668045044606e2022c753059a000c00d8045045e3f4401f867b1ed64c72022c0d508e6000c38d86831262227451588bf029a1aa460640418006009c08083db046201043268045006e19ec72a821e808b040404780028083040400183db0e36071c013801b281608c438d80370cf6039c98e8090804f000c1ad80410112019c02280d50ea6006c00182850dc21c6c5158ea51512356438e87d9113a201c1c387e9004e43fc33a81a3036211dc1c587f9242e090446e40458332035400d81b908e6000c1ad8227029e1d4c38d8fd129424e941c380268083006c001807902023a340c240278d021a0c0888748804701b4080401f82c6041a009c0ed0371000e00180130046007c0dc949f037d008e38b801a803f04ec00f802300a603241bf801b01aa009c7e880c901aa0734288819900361c5c88585870179009e38b86e129c608e446d9171067a43e443586bf06564d42011c01f06420d4c6f98def0e3a1fa44078095004e008c03b9561047205d40cd81930765009e8e780a50f8a029c061968b04ca305200fc305009a017a009c003042a05aca4f81968007006c38b800302da065c37080130396007c04f88db117e212c3b4940b060e00dc32b867b045e059450b81d504364ee200fc7170ea6065ca058037059a045a009c0790036000c0b68013013e13d41c0875503aa007c0b28037043a584200fc1d5013e))) (q (ReplayFast.packedGroup 6 0xe0c1ee872d059206ba008c0030eb20e0c1eb83dd05ea009c0088322804b000c3ac80c68037000c016801b004a310c28686df133a04841258101003a14d43ac86f5001e479409c803b22d2049c42a885316ce21fc1c185b902ae00fcabd895f0e923f5410980411ad6236a020c06f23d639e201fc003005a006c0128c430a1a04841258101007645a442b876b070e0e6cb2a8c1e8077000c01d8121005a006c09c87590dea4794007824b0202007429a85870b62257c79c896307761a6479b403b8006006c01286f5049604040168c430a1a1b7c090801d067e161c4af95e5070e307cb2a871b2b0d0096001803b04ae00b41258101003a14d401284f52bea000c12581010dea00b428686df04ae048400e833f0b0e257caf28387007e145409387ed2caa2d9201fc00300361bd4af2875923ca003c090824b070603cc09f81af01ca03dc0e44025800600b41258101003a14d412b84f52bea006c00786f5070200ec28686df004a0484379833f0b0e16442c7895f2bca0e1c01f89b5218a30a407983332caa06a411a87ed02c221ec45587f72bfe146ca7283670bde17c4094811d03ca07645da403f80061bd4af28759003a092c4af91e50036003c1c081210cd24a34543867b03ae417407983bb05a2514cb3d948501c900ee001802504ae00b4090824b0202006c00e85350eb2316433484f5027257d437a800f23ca00ec1c0928d02fa097c0798b6903c216fc79a896310fe09cc0af403b8006006c00789a302421d6401d804d276e0cc406e83c31cf2039201dc0030dea2efc18889a304ae092c00d875904aa30841428f611ebe4f3406e40258076000c01681210496040400d801d0eb21bd4007802523ca1c3427a81390cba3e5c22d8f408077095c001802d003a14d4204850d0e2e4d4a016c00300363114125810104ae00b413080378bd200ce341822a805b000c016840118a6006c622840918ca14cc12b824b0dbe285c0de867b04622f041888f4516d6002c8688c22805b000c12581010036311427a8c530242007429a8033006e116c220844d279a00b40a38c650cba4d3c7658f8f10fa054428d403780060074090824b0202006c62284f5006600dc22a843b005a246463281450cba026a016c003003a092c080801b188a13d4019802d0a261bdc62985350be6012c299962e806f000c00e81210496040400d8c4509ea00cc0168c53024e2dac86d865d18ca285c0de867b1fce095c0058bc120fa0a146114033800614d4229845917b500b600182610cae092c080801b188a13d400e82211e7a41a42269060805702dc001401b8006006c12b8027221e00b45e385e700562efc2868759049602845dc92d30e2e1bcc1999104805b000c12581010056006c88792d302421d6405082570e2e00b462c8c290a1a0a141cb871d11aa21543ff88952c4e31fc06682c2805b000c125802b02421d6400d80a1221e009c12b8583070632144d28c2b0cce093411d865d02aa04e47a6402b8006006c3ac824b0142443c013825718ca308c4d28bc0804f0f8c001401b8006006c0908027218a19a48c79495079e000c090824b020200ac5b48c5b03c2195c09c825d1fc648a47ae402b800604840158b730cae04e412e95e71eb900ae0938120804f048400d950d2101006e090801b004e049c0018993036a2dca013c003003a1c341258101024217f424885350cba049c5b5850d0272009c2c38ff722d22144429811d06de21fc2dc81db1e8201bc1348eeb08da27140f5852f1e65009e001812116d604e400e870d0496040401381db00563e6c7a085b108b63e5a015d5e70005009e001801d0e1a1c240138145028e59a456092292932034c02b80d0804f000c0908b6b02720074125853512c601cc4af401b8cba000c0908c5316d2009409c801d0e121c34125810103c217f429a875923ca258c8a28e4500e6411c4af801b0c7a04d2012c003132606d462d40238006007422f917480372a94188824d0296370c811949f079a48d409081471e81004e001807b2abe54bc9b283c900921c6c001801d0e121d648f28aa50622399416e40098006131425e872f2c521902002c07d0101000e01380230316053c7e880030026006407e81970012001434081cd029a01e4080835d037600f40128679003600dc9b88524804f008c001801301463f442c180868007000c107400581f20212001c00506b6000a002c0050026009c38d86e111aa1c748ef87e9005600b406b8174805b009c7ef8004805700143708e81004f00140e5802702d60854a4f4027802608540c14005800a065c0028003810a03e4001400583320e247e8871b11aa00148ef816121ce0a040138013035624ac0ed84f6804f06647e8871b07124e940a740258eaa0162011c0cb0dc2004c0118025005a02bc01380c902f2447c0b28187049e1c6cb2d4027805a032c0928142804b032c01b812b0046083c00980c902ca1c6c1ed952d046200ec8ef80eb030d008e06a8719002615fc3a980cb004614042ee85a1041e024c09e80250d6601c478640258dc200dc09588bd030e2cbc0b240238196083c00987530256076c28081fd0126093c0c39217100e1f840118037015a090c8f68164804719e403f8a768027004c0018fd1004e0d6c01f80fe8027008c001871b004e088c27a8fd110ba21f401285870b76) (q (ReplayFast.packedGroup 6 0x1812007c121001e502c00ec01716950056286905f138d004e05781010256005cade40058056161c00980af000a0054014401b802e098200ac0e30201004e2c3801b00230054002c0050256005c0094005800a004200dc02903ce0064004800b003a007c00083870d020c640138c8e8033008c29a801900360024095919700c6010a014c1210012002c00e8133070e4eec5a540278762438a012c02308be000a00bc25d0023002c000400d8036005c008800c800b0014a82400380060014b1e4023a3a2000a010d4f70005007eab28002803b54ac001401b8ea2000a00bc6f700050056002824e8027001458440118cce000a007c66900050036388800280173cf4001400786a20016001801d000e004400a875900560014005867b003e1c2400640058006004400a8759070649fc002800f005602bc00d8a990026323464e949f09ea2f3ca30867b01e6007c074964104c1004e001801b001e004400a8759070649fc1ed82311456226c54c949f002633ac5f187b3052233a2009c003001e2a64015802f015d00460018017001e006c0028125170e00ac00a8679002600f419680af000e007438686e12b7600442f1805a802f005c01287170059005e00a867b003e0094001800f005602bc27a80050036007429a8717022a00dc5cb4005802a003c00d86e1000a211445e888d005a2ca43d9867b003e2c9a002c003001e005c587801500361d64002823104722b145949461052203ccb208b26800b000c0078017161e00ac057801b003a14d41ed8113000a1f9c441802927c50016001801b001e005c58783db022600549268ac50062001459396411651005e00180150eb2018400a867900361b84009803d0e323afc0114015801e006c00a8017164a08fc32e8021004e580200bc0150036005c11f865d004200cc001865d0036007429a96012bd61adc35c80388043000c007802b0eb2028454c808c802f003c0214015801e005400d8ce7047e0f6c646865d14222c3c671812502722e1c0868be300060dec003801d0e121c343ac93b72bca579c010804d1e9a05c48084015802a005c001800f003600ac00380af047e197400e87090a6a599444590071a1100ce0078010802f00540078d04802b003c0218003001e00ac05784f50036007429a823f07b600540898029002e16d2014c003003a001c384963a802f006c031887c802b04e4001865d003608fc0158007003a1c3400b9499028a3e5c22d942f1cae3d048d483cd0029005e001802b000e007438690311e9a4f340a34013800600740098006801f000c00d8759002e1c6438d8079025600a4089838301e604b4050800f035100a600d80170e2e47f2013c717004b47f400d40178006001c00e870d003601e4097812b004e00d41c080290cf6007c0b48025002e2aac92c8ab709ea195c834844d0c26480c2f18032804b000c01a80290cf6009400d812b003a14d405580030cf60074003870d251a0e0400d861b0c2608c412486d30bea0f6c089916d13ca39641de90c6805300a40018027003604ac03c812f003a14d41d38017155623b48a384090cba0b6c43e88ad040100a60018027003604ac0038079003a1c24370853500762d0c58b803f0052044a01fc079003604ac5a18027162e00d4002850f007e2d32002c0030eb20014063403f800613d400e80070e1214d4239963b266100163968381000e04b400281a9035a1b5416094188077000c01a8027003604ac03c801d0a6a08fc32e83db022600ec58a9673000a142cb358b468077000c00d812b047e0f6c089865d065a00d41c08027003a14d401d8913162214344c48b190006007400387090eb20e6c9db95e50042592458081d316b203ea01dc4092ce613d409680f31706182a01ac027003604ac03c802d003600d47ef803a806b2b2c56180350077002c0894035800600be003801d0e12006c3708535005302642f589b2804f000c00d812b0eb2009c0148061005b006ca4f8aa48053000c03c801b0eb202c41ed8113014200b2013c003003604ac09780270d6200f42878029005b502c8a340298006006c013832d0dc200c49019259156e195c37895ee80274d9492180128047000c003801d0e1a463a00fc029000500369db80ce800b03cc0028027025a011c09b8bd7038200340bf80d88023006c12c8b1e800f000c0038993036a284a004c1d70005001e0018383000e003c054875924fe248c3268009002207e437a8583281e190400d801d0a6a04ac8ee80032c524d4c5d9850b003d004600d8043153244fa004c003000e0e0c0078583281e1bd40fc8011080200240378f230eb249fc9b789931e7a0172008c003003a11644914007800600b41c187590022001c8c640118006248c334864d1326004400d80f3006a3cf40118113065e0384017803b02662d2a01dc0030036007429a81b2805f006c58c8b170796519a011c0030eb20074491870523ca008a016c03500061d641c183dd005a03d4017872d035d00be00183830eb20f7401680f5063a036c06283d713263cf4000801d1246114c22f81d729a23eac0e880dd26fe092c008801b004a07dc31e802f021245d46ce8e3f163209f4561402d80060074491845313261d641c183d707ba0bd479e8fab03a203749bf801106460364b14802d00aa067c720802302662c62016c0030eb2) (ReplayFast.packedGroup 1 0x7001a004401580130002005c593801918b5000600d802b004a001400980150242000c004800b00d2003c00e80010d6a35ec11f826f0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40258 : (runProg 6 (evenMask 217) (s40258,get4 s40258 0) p40258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h10 h20 h27 h28 h30 h46 h54 h56 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3606,Z7489,(R u1 Z3 1)⟩,⟨(R Z805 u76 76),Z4447,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1712,(R Z5279 u107 107),Z1712,Z1712⟩,⟨Z2576,Z6518,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3761,(R Z7688 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z4666,Z1023,Z1023⟩,⟨Z1899,(R (R Z5404 u90 90) u117 117),Z1899,Z1899⟩,⟨Z2825,Z6801,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z3988 u76 76) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R Z4829 u76 76) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2067 100),(R (R Z5753 u106 106) u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6932,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z644,(R Z4216 u106 106),Z644,Z644⟩,⟨(R u126 Z1541 126),(R Z4982 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),Z6002,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,(R Z7253 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,Z7519,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4548,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1754 100),(R (R Z5330 u90 90) u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2620,Z6650,Z2620,Z2620⟩⟩,⟨⟨Z295,Z3805,(R Z7735 u28 28),Z295⟩,⟨(R Z1075 u117 117),(R Z4715 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5552 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6822,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u10 Z447 10),(R Z4020 u76 76),(R u10 Z447 10),(R u10 Z447 10)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4860 u76 76) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2157 u46 46),(R (R Z5775 u106 106) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3201 126),Z6990,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z692,(R (R Z4275 u90 90) u106 106),Z692,Z692⟩,⟨(R u127 Z1594 127),(R Z5024 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2435 127),(R Z6255 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3434,Z7295,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,Z7582,(R u1 Z41 1)⟩,⟨Z881,(R Z4581 u106 106),Z881,Z881⟩,⟨(R u100 Z1849 100),(R Z5350 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2660,Z6726,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z320 71),Z3854,(R Z7754 u28 28),(R u71 Z320 71)⟩,⟨Z1112,(R Z4771 u76 76),Z1112,Z1112⟩,⟨Z1974,(R Z5609 u106 106),Z1974,Z1974⟩,⟨(R u57 Z2948 57),Z6850,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4044 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u27 Z1355 27),(R Z4881 u76 76),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2252,(R Z5809 u107 107),Z2252,Z2252⟩,⟨(R u127 Z3255 127),Z7200,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4297 u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,(R (R Z5199 u90 90) u107 107),Z1640,Z1640⟩,⟨Z2481,Z6394,Z2481,Z2481⟩,⟨Z3475,Z7337,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3732,Z7610,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),Z4624,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1865 100),(R (R Z5382 u90 90) u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6779,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z337 7),Z3879,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R (R Z4793 u76 76) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5648 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6906,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z599,Z4103,Z599,Z599⟩,⟨(R Z1470 u30 30),(R Z4933 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),(R Z5848 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3321,Z7233,Z3321,Z3321⟩⟩,⟨⟨Z771,Z4400,Z771,Z771⟩,⟨(R u1 Z1663 1),Z5245,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2506,Z6443,Z2506,Z2506⟩,⟨Z3564,Z7419,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,Z7494,(R u1 Z9 1)⟩,⟨(R Z809 u76 76),Z4462,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1729,Z5286,Z1729,Z1729⟩,⟨(R Z2585 u54 54),(R Z6538 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z268,Z3775,(R Z7692 u28 28),Z268⟩,⟨Z1041,Z4675,Z1041,Z1041⟩,⟨(R Z1920 u117 117),(R (R Z5413 u90 90) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2832 56),Z6807,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z3996 u76 76),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R u20 Z1187 20),(R Z4833 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2080 u120 120),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3107,Z6942,Z3107,Z3107⟩⟩,⟨⟨Z651,Z4235,Z651,Z651⟩,⟨(R u27 Z1554 27),Z5007,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2402,Z6026,Z2402,Z2402⟩,⟨Z3386,Z7258,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7529 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z4559 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R Z5334 u90 90),Z1779,Z1779⟩,⟨Z2630,Z6698,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z302 7),Z3823,(R Z7739 u28 28),(R u7 Z302 7)⟩,⟨Z1082,(R Z4737 u76 76),Z1082,Z1082⟩,⟨Z1954,Z5564,Z1954,Z1954⟩,⟨(R u57 Z2936 57),Z6835,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u10 Z455 10),(R Z4026 u76 76),(R u10 Z455 10),(R u10 Z455 10)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z4864 u76 76) u106 106) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2198,(R (R Z5784 u106 106) u117 117),Z2198,Z2198⟩,⟨(R u126 Z3205 126),(R Z6998 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z701 u74 74),(R Z4281 u90 90),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1614,Z5034,Z1614,Z1614⟩,⟨(R Z2449 u107 107),Z6294,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3446,Z7308,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,Z7587,(R u1 Z45 1)⟩,⟨Z909,(R Z4594 u107 107),Z909,Z909⟩,⟨(R u100 Z1853 100),(R Z5366 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2664,Z6751,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z325 71),Z3861,(R Z7760 u28 28),(R u71 Z325 71)⟩,⟨Z1118,(R Z4776 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R (R Z5613 u106 106) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6858,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4059 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z4887 u76 76),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2261,Z5821,Z2261,Z2261⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7205 u28 28),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4305 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1644,(R Z5203 u90 90),Z1644,Z1644⟩,⟨Z2486,Z6406,Z2486,Z2486⟩,⟨Z3517,Z7344,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z7625,Z141⟩,⟨(R u20 Z971 20),(R Z4635 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1869 100),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 Z2706 100),Z6784,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z341 7),(R Z3911 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z4813 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5712 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6912,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,Z4114,Z620,Z620⟩,⟨Z1484,(R (R Z4942 u90 90) u106 106),Z1484,Z1484⟩,⟨Z2332,Z5954,Z2332,Z2332⟩,⟨Z3335,Z7240,Z3335,Z3335⟩⟩,⟨⟨Z778,(R Z4406 u117 117),Z778,Z778⟩,⟨(R u1 Z1674 1),Z5261,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),Z6466,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z7439,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7499,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z4516 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),Z5292,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2605,(R Z6555 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z287,Z3782,Z7699,Z287⟩,⟨Z1049,Z4688,Z1049,Z1049⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨(R (R Z2874 u117 117) u120 120),Z6813,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4007 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z4850 u76 76) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2095 57),(R Z5763 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3119,(R Z6961 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u10 Z657 10),(R Z4258 u90 90),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨(R u27 Z1559 27),(R Z5013 u106 106),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2408,(R Z6062 u28 28),Z2408,Z2408⟩,⟨Z3415,Z7278,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,Z7559,(R u65 Z33 65)⟩,⟨Z864,(R Z4563 u106 106),Z864,Z864⟩,⟨(R Z1790 u36 36),(R Z5341 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2638,Z6717,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z306 7),Z3829,(R Z7744 u28 28),(R u7 Z306 7)⟩,⟨(R Z1099 u54 54),(R Z4743 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1961,(R Z5577 u117 117),Z1961,Z1961⟩,⟨(R u57 Z2940 57),(R Z6841 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u10 Z460 10),(R Z4032 u76 76),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u57 Z1244 57),(R (R Z4870 u76 76) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,(R Z5796 u107 107),Z2212,Z2212⟩,⟨(R u126 Z3209 126),Z7027,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z705,(R Z4286 u90 90),Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),Z5045,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z6350,Z2463,Z2463⟩,⟨Z3454,Z7323,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R Z7591 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4602 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1857 100),(R Z5371 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2668,Z6759,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R Z7765 u28 28),(R u71 Z329 71)⟩,⟨Z1124,(R Z4782 u76 76),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R Z5623 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6874,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,Z4071,Z551,Z551⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z4894 u76 76) u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2268 u36 36),(R Z5828 u117 117),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7217 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4370,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1652,(R Z5231 u117 117),Z1652,Z1652⟩,⟨Z2495,Z6414,Z2495,Z2495⟩,⟨Z3524,(R Z7358 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3752,Z7634,Z194⟩,⟨(R u20 Z977 20),Z4650,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1874,(R Z5392 u90 90),Z1874,Z1874⟩,⟨(R Z2740 u54 54),Z6790,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3975 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z4818 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5723 u107 107),Z2030,Z2030⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6920,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z626,(R Z4191 u90 90),Z626,Z626⟩,⟨(R Z1495 u125 125),(R Z4946 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),Z5977,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3352,Z7244,Z3352,Z3352⟩⟩,⟨⟨Z783,Z4425,Z783,Z783⟩,⟨(R u65 Z1694 65),(R Z5269 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),(R Z6494 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3577,(R Z7447 u28 28),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7513,(R u65 Z21 65)⟩,⟨(R u1 Z828 1),Z4535,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1741 100),(R Z5299 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2611,(R Z6566 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z291,Z3787,Z7723,Z291⟩,⟨Z1070,Z4702,Z1070,Z1070⟩,⟨Z1937,(R Z5545 u106 106),Z1937,Z1937⟩,⟨(R u56 Z2897 56),Z6817,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4012 u76 76) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4854 u76 76),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2128 121),(R Z5769 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6969,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z681,(R Z4270 u90 90),Z681,Z681⟩,⟨Z1582,(R (R Z5017 u106 106) u117 117),Z1582,Z1582⟩,⟨(R Z2426 u63 63),Z6190,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3424,Z7287,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3689,Z7574,(R u10 (R u1 Z37 1) 10)⟩,⟨(R u20 Z875 20),(R Z4570 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1845 100),(R Z5345 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2649,(R Z6721 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z315 7),Z3835,(R Z7750 u28 28),(R u7 Z315 7)⟩,⟨Z1103,(R (R Z4747 u76 76) u117 117),Z1103,Z1103⟩,⟨Z1969,Z5602,Z1969,Z1969⟩,⟨(R u57 Z2944 57),(R Z6845 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4036 u76 76) u117 117),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u121 Z1280 121),(R Z4876 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,(R Z5802 u107 107),Z2245,Z2245⟩,⟨(R u127 Z3245 127),(R Z7192 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4292 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1635,(R Z5194 u90 90),Z1635,Z1635⟩,⟨(R (R Z2477 u46 46) u64 64),Z6374,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3469,Z7330,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3725,(R Z7595 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z4614 u107 107),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u100 Z1861 100),(R (R Z5376 u90 90) u106 106),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u20 Z2675 20),Z6764,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z333 71),Z3875,Z7808,(R u71 Z333 71)⟩,⟨Z1128,(R (R (R Z4789 u76 76) u90 90) u106 106),Z1128,Z1128⟩,⟨(R u7 Z1996 7),(R Z5634 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2965,Z6901,Z2965,Z2965⟩⟩,⟨⟨(R u10 Z559 10),(R Z4084 u106 106),(R u10 Z559 10),(R u10 Z559 10)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z4926,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z5839 u117 117),Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z7223,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4383 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1656,(R Z5238 u107 107),Z1656,Z1656⟩,⟨Z2502,Z6430,Z2502,Z2502⟩,⟨Z3531,Z7409,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R Z7647 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z986 20),(R Z4658 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1888,(R Z5398 u90 90),Z1888,Z1888⟩,⟨(R u126 Z2815 126),Z6795,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z3984 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R (R Z4822 u76 76) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u36 36),Z5738,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6926,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z632,Z4211,Z632,Z632⟩,⟨(R Z1499 u125 125),Z4968,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2377 126),(R Z5990 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,(R Z7249 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z798,(R Z4434 u107 107),Z798,Z798⟩,⟨(R u65 Z1701 65),(R (R Z5273 u106 106) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6506,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R Z7451 u28 28),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7490,(R u1 Z4 1)⟩,⟨(R Z806 u76 76),Z4450,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1717,(R Z5280 u107 107),Z1717,Z1717⟩,⟨(R Z2581 u54 54),Z6522,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z247,Z3762,(R Z7689 u28 28),Z247⟩,⟨Z1025,Z4667,Z1025,Z1025⟩,⟨Z1902,(R Z5406 u90 90),Z1902,Z1902⟩,⟨(R u56 Z2826 56),Z6802,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3993 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z4830 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2069 100),(R (R Z5754 u106 106) u107 107),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6933,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z646,Z4223,Z646,Z646⟩,⟨(R u126 Z1542 126),(R Z4987 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2394 126),Z6010,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,(R Z7254 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7520,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R (R Z4554 u106 106) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,(R (R Z5331 u90 90) u107 107),Z1757,Z1757⟩,⟨Z2623,Z6653,Z2623,Z2623⟩⟩,⟨⟨Z296,Z3806,(R Z7736 u28 28),Z296⟩,⟨Z1076,(R Z4716 u117 117),Z1076,Z1076⟩,⟨Z1951,(R Z5557 u107 107),Z1951,Z1951⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6829 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u10 Z450 10),(R Z4022 u76 76),(R u10 Z450 10),(R u10 Z450 10)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4861 u76 76) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2194,(R Z5777 u106 106),Z2194,Z2194⟩,⟨(R u126 Z3202 126),(R Z6993 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z693,(R (R Z4276 u90 90) u106 106),Z693,Z693⟩,⟨(R u127 Z1595 127),(R (R Z5025 u107 107) u117 117),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2437 127),Z6269,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3441,(R Z7297 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,Z7583,(R u1 Z42 1)⟩,⟨Z882,(R Z4582 u106 106),Z882,Z882⟩,⟨(R u100 Z1850 100),(R (R Z5363 u90 90) u106 106),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2661,Z6729,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),Z3858,(R Z7755 u28 28),(R u71 Z321 71)⟩,⟨Z1113,(R Z4773 u76 76),Z1113,Z1113⟩,⟨Z1975,(R Z5610 u106 106),Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z6852,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4054,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u27 Z1358 27),(R Z4883 u76 76),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2254,(R (R Z5812 u107 107) u117 117),Z2254,Z2254⟩,⟨(R u127 Z3256 127),Z7202,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4298 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1641,(R Z5200 u90 90),Z1641,Z1641⟩,⟨Z2482,Z6395,Z2482,Z2482⟩,⟨Z3509,Z7338,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,Z7614,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z4627,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u100 Z1866 100),(R (R Z5383 u90 90) u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2694,Z6780,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z338 7),Z3881,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R (R Z4794 u76 76) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R (R Z5708 u106 106) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z602,(R Z4106 u117 117),Z602,Z602⟩,⟨(R Z1471 u30 30),Z4935,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2320 u46 46),Z5855,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3323,Z7234,Z3323,Z3323⟩⟩,⟨⟨Z774,Z4402,Z774,Z774⟩,⟨(R u1 Z1666 1),(R Z5258 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6446,Z2507,Z2507⟩,⟨Z3566,Z7421,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,Z7496,(R u1 Z11 1)⟩,⟨(R Z810 u76 76),Z4463,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1730,Z5287,Z1730,Z1730⟩,⟨(R Z2586 u54 54),(R Z6542 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z269,Z3776,(R Z7693 u28 28),Z269⟩,⟨Z1044,(R Z4679 u117 117),Z1044,Z1044⟩,⟨(R Z1921 u117 117),Z5519,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2838,(R Z6808 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R Z3998 u76 76),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z4834 u76 76) u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2083,(R (R Z5759 u106 106) u107 107),Z2083,Z2083⟩,⟨Z3115,(R Z6949 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z652,(R Z4239 u117 117),Z652,Z652⟩,⟨Z1555,(R Z5008 u117 117),Z1555,Z1555⟩,⟨Z2403,Z6046,Z2403,Z2403⟩,⟨Z3390,Z7266,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z7535,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4560 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u36 36),(R Z5335 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2632,Z6710,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z303 7),Z3826,(R Z7740 u28 28),(R u7 Z303 7)⟩,⟨Z1088,(R Z4740 u76 76),Z1088,Z1088⟩,⟨Z1957,Z5570,Z1957,Z1957⟩,⟨(R u57 Z2937 57),Z6836,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u10 Z456 10),(R Z4028 u76 76),(R u10 Z456 10),(R u10 Z456 10)⟩,⟨Z1235,(R (R Z4866 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2204,(R Z5789 u107 107),Z2204,Z2204⟩,⟨(R u126 Z3206 126),(R Z6999 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z702,(R Z4282 u90 90),Z702,Z702⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5038 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6298,Z2454,Z2454⟩,⟨Z3447,Z7309,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R Z7588 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4595 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1854 100),(R Z5367 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2665,Z6753,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),Z3862,(R Z7761 u28 28),(R u71 Z326 71)⟩,⟨Z1119,(R Z4777 u76 76),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z5615 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6861,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u10 Z547 10),(R Z4060 u90 90),(R u10 Z547 10),(R u10 Z547 10)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z4889 u76 76),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R Z2264 u36 36),Z5823,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7211,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4306 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,(R (R Z5204 u90 90) u117 117),Z1646,Z1646⟩,⟨Z2487,(R Z6409 u28 28),Z2487,Z2487⟩,⟨Z3519,(R Z7353 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3739,Z7627,(R u20 Z158 20)⟩,⟨(R u20 Z973 20),Z4642,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z1870 100),(R (R Z5388 u90 90) u107 107),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6786,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z3966,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z4815 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R (R Z5713 u106 106) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6915,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,Z4115,Z621,Z621⟩,⟨Z1485,(R (R Z4943 u90 90) u107 107),Z1485,Z1485⟩,⟨Z2334,Z5963,Z2334,Z2334⟩,⟨Z3339,Z7241,Z3339,Z3339⟩⟩,⟨⟨Z779,(R Z4408 u117 117),Z779,Z779⟩,⟨(R u1 Z1675 1),(R Z5264 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2521 57),Z6482,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z7440,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7502 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4528,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1736 u36 36),Z5293,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2607,(R Z6559 u28 28),Z2607,Z2607⟩⟩,⟨⟨Z288,Z3783,Z7703,Z288⟩,⟨Z1051,(R Z4695 u117 117),Z1051,Z1051⟩,⟨Z1925,(R (R Z5542 u106 106) u107 107),Z1925,Z1925⟩,⟨(R u56 Z2884 56),Z6814,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4008 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,(R Z4851 u76 76),Z1196,Z1196⟩,⟨(R u57 Z2100 57),(R (R Z5764 u106 106) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3120,Z6962,Z3120,Z3120⟩⟩,⟨⟨(R u10 Z663 10),(R Z4260 u90 90),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨(R u27 Z1564 27),(R Z5014 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2422 u63 63),Z6098,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3417,Z7281,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z7561,(R u65 Z34 65)⟩,⟨(R u20 Z866 20),(R Z4564 u106 106),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u100 Z1792 100),(R (R Z5342 u90 90) u106 106),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2644,Z6718,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z308 7),Z3830,(R Z7745 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4744 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,(R Z5582 u117 117),Z1963,Z1963⟩,⟨(R u57 Z2941 57),(R Z6842 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u10 Z461 10),(R (R Z4033 u76 76) u117 117),(R u10 Z461 10),(R u10 Z461 10)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z4871 u76 76) u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2213,(R Z5797 u107 107),Z2213,Z2213⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7186,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4288 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5047 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z6358,Z2472,Z2472⟩,⟨Z3455,Z7325,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7592 u28 28),(R u65 Z68 65)⟩,⟨(R Z915 u90 90),(R Z4603 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1858 100),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u20 Z2670 20),Z6760,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z330 71),Z3868,(R Z7766 u28 28),(R u71 Z330 71)⟩,⟨Z1125,(R (R Z4785 u76 76) u90 90),Z1125,Z1125⟩,⟨(R u7 Z1992 7),Z5626,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6876,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z553,Z4078,Z553,Z553⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z4896 u76 76),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u100 Z2285 100),Z5830,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7219,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4379,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1653,Z5233,Z1653,Z1653⟩,⟨Z2498,Z6418,Z2498,Z2498⟩,⟨Z3527,(R Z7360 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3753,Z7637,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z980 20),Z4651,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1879,(R (R Z5393 u90 90) u117 117),Z1879,Z1879⟩,⟨(R Z2741 u54 54),Z6791,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3976 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z4819 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2038 56),(R Z5728 u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z6922 u28 28),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z628,(R Z4192 u90 90),Z628,Z628⟩,⟨(R Z1496 u125 125),(R Z4947 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),Z5978,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3353,Z7245,Z3353,Z3353⟩⟩,⟨⟨Z787,Z4427,Z787,Z787⟩,⟨(R u65 Z1695 65),(R Z5270 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6495 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7448 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7515,(R u65 Z22 65)⟩,⟨(R u1 Z830 1),(R Z4539 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1744,Z5301,Z1744,Z1744⟩,⟨Z2612,Z6626,Z2612,Z2612⟩⟩,⟨⟨Z292,Z3789,Z7725,Z292⟩,⟨(R Z1072 u117 117),Z4703,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5546 u106 106),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6818,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4014 u76 76) u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1210,(R (R Z4855 u76 76) u117 117),Z1210,Z1210⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5770 u106 106) u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z682,(R Z4271 u90 90),Z682,Z682⟩,⟨(R u127 Z1583 127),(R Z5019 u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2429,(R Z6194 u28 28),Z2429,Z2429⟩,⟨Z3425,Z7290,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R Z7578 u28 28),(R u1 Z38 1)⟩,⟨(R u20 Z877 20),(R Z4571 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1846 100),(R Z5346 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2651,Z6722,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),Z3837,(R Z7751 u28 28),(R u7 Z317 7)⟩,⟨Z1105,(R Z4749 u76 76),Z1105,Z1105⟩,⟨Z1971,(R Z5604 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2945 57),(R Z6846 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u27 Z509 27),(R Z4041 u76 76),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4877 u76 76),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2246,(R (R Z5803 u107 107) u117 117),Z2246,Z2246⟩,⟨(R u127 Z3246 127),Z7195,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4294 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R Z5195 u90 90),Z1637,Z1637⟩,⟨(R (R Z2478 u46 46) u64 64),Z6382,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3470,Z7332,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3726,(R Z7596 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z4616 u107 107),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u100 Z1862 100),(R (R Z5377 u90 90) u106 106),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u56 Z2677 56),(R Z6769 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z334,Z3876,Z7810,Z334⟩,⟨Z1129,(R (R (R Z4790 u76 76) u90 90) u107 107),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5636,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6903,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u10 Z561 10),(R Z4086 u107 107),(R u10 Z561 10),(R u10 Z561 10)⟩,⟨Z1447,(R Z4927 u106 106),Z1447,Z1447⟩,⟨Z2313,Z5841,Z2313,Z2313⟩,⟨(R u126 Z3306 126),Z7224,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z758,(R Z4386 u107 107),Z758,Z758⟩,⟨Z1657,Z5239,Z1657,Z1657⟩,⟨Z2503,Z6434,Z2503,Z2503⟩,⟨Z3533,Z7412,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3758,(R Z7650 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z989 20),(R Z4659 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1893,(R (R Z5399 u90 90) u117 117),Z1893,Z1893⟩,⟨(R u126 Z2816 126),(R Z6796 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3985 u76 76) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z4824 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2057 100),Z5741,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3071,Z6928,Z3071,Z3071⟩⟩,⟨⟨Z635,(R Z4213 u106 106),Z635,Z635⟩,⟨(R u126 Z1530 126),(R Z4969 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),(R Z5991 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,(R Z7250 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z799,Z4438,Z799,Z799⟩,⟨(R u65 Z1703 65),(R Z5275 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),Z6509,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3594,Z7470,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7491 u28 28),(R u1 Z5 1)⟩,⟨(R Z807 u76 76),Z4451,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1718,(R Z5283 u107 107),Z1718,Z1718⟩,⟨(R Z2582 u54 54),Z6526,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z265,Z3763,(R Z7690 u28 28),Z265⟩,⟨Z1032,Z4668,Z1032,Z1032⟩,⟨Z1908,(R (R Z5408 u90 90) u117 117),Z1908,Z1908⟩,⟨(R u56 Z2828 56),Z6803,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z386,(R Z3994 u76 76),Z386,Z386⟩,⟨Z1182,(R Z4831 u76 76),Z1182,Z1182⟩,⟨Z2071,(R (R Z5755 u106 106) u107 107),Z2071,Z2071⟩,⟨Z3105,Z6935,Z3105,Z3105⟩⟩,⟨⟨Z647,Z4227,Z647,Z647⟩,⟨(R u126 Z1546 126),Z4989,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2396 u106 106),Z6014,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3384,(R Z7255 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7525 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R Z4555 u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),(R Z5332 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2625,Z6675,Z2625,Z2625⟩⟩,⟨⟨Z297,Z3808,(R Z7737 u28 28),Z297⟩,⟨Z1077,(R Z4734 u76 76),Z1077,Z1077⟩,⟨Z1952,Z5560,Z1952,Z1952⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6830,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u10 Z452 10),(R Z4023 u76 76),(R u10 Z452 10),(R u10 Z452 10)⟩,⟨(R Z1232 u120 120),(R (R Z4862 u76 76) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2195,(R (R Z5779 u106 106) u117 117),Z2195,Z2195⟩,⟨(R u126 Z3203 126),(R Z6995 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z699 u74 74),(R (R Z4278 u90 90) u107 107),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨(R Z1600 u91 91),(R Z5027 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u127 Z2441 127),Z6271,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3443,Z7301,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3708,Z7584,(R u10 (R u1 Z43 1) 10)⟩,⟨Z884,(R Z4583 u106 106),Z884,Z884⟩,⟨(R u100 Z1851 100),(R (R Z5364 u90 90) u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2662,Z6749,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R Z7757 u28 28),(R u71 Z322 71)⟩,⟨Z1114,(R (R Z4774 u76 76) u106 106),Z1114,Z1114⟩,⟨Z1976,(R Z5611 u106 106),Z1976,Z1976⟩,⟨(R u121 Z2951 121),Z6854,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4055,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u27 Z1361 27),(R Z4884 u76 76),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2255,Z5818,Z2255,Z2255⟩,⟨(R u127 Z3257 127),Z7203,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4299 u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1642,(R Z5201 u90 90),Z1642,Z1642⟩,⟨Z2484,Z6398,Z2484,Z2484⟩,⟨Z3512,Z7340,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,Z7616,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z4630,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u100 Z1867 100),(R (R Z5384 u90 90) u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2695 100),Z6782,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3895 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5710 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6909,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z605,(R Z4107 u117 117),Z605,Z605⟩,⟨(R Z1472 u30 30),(R Z4938 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2323,(R Z5858 u117 117),Z2323,Z2323⟩,⟨Z3327,(R Z7238 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z776,Z4403,Z776,Z776⟩,⟨(R u1 Z1669 1),(R Z5259 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2509 57),(R Z6455 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7436,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,Z7497,(R u1 Z12 1)⟩,⟨Z811,Z4464,Z811,Z811⟩,⟨Z1732,(R Z5288 u117 117),Z1732,Z1732⟩,⟨Z2599,(R Z6550 u28 28),Z2599,Z2599⟩⟩,⟨⟨Z270,Z3778,(R Z7694 u28 28),Z270⟩,⟨Z1046,Z4685,Z1046,Z1046⟩,⟨(R Z1922 u117 117),(R Z5532 u106 106),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u127 Z2868 127),Z6809,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u10 (R u1 Z395 1) 10),(R Z3999 u76 76),(R u10 (R u1 Z395 1) 10),(R u10 (R u1 Z395 1) 10)⟩,⟨(R u56 Z1191 56),(R Z4836 u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2086 57),(R Z5761 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3117,Z6959,Z3117,Z3117⟩⟩,⟨⟨(R u10 Z653 10),Z4247,(R u10 Z653 10),(R u10 Z653 10)⟩,⟨Z1556,Z5010,Z1556,Z1556⟩,⟨Z2405,Z6050,Z2405,Z2405⟩,⟨Z3412,Z7267,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,Z7548,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4561 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),(R (R Z5336 u90 90) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2635,Z6715,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z304 7),Z3827,(R Z7742 u28 28),(R u7 Z304 7)⟩,⟨(R Z1097 u30 30),(R (R Z4741 u76 76) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1959,(R Z5573 u117 117),Z1959,Z1959⟩,⟨(R u57 Z2938 57),Z6837,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u10 Z458 10),(R Z4030 u76 76),(R u10 Z458 10),(R u10 Z458 10)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z4868 u76 76) u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2207,(R (R Z5792 u107 107) u117 117),Z2207,Z2207⟩,⟨(R u126 Z3207 126),Z7016,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z703 u74 74),(R Z4283 u90 90),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5040,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6306,Z2459,Z2459⟩,⟨Z3451,Z7320,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R Z7589 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4598 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1855 100),(R Z5368 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2666,(R Z6754 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z327 71),Z3863,(R Z7763 u28 28),(R u71 Z327 71)⟩,⟨Z1121,(R Z4778 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R Z5618 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6864,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u10 Z548 10),Z4066,(R u10 Z548 10),(R u10 Z548 10)⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R Z4890 u76 76) u117 117),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R Z2266 u36 36),(R Z5824 u117 117),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7213,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4307 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,(R Z5206 u90 90),Z1649,Z1649⟩,⟨Z2489,(R Z6410 u28 28),Z2489,Z2489⟩,⟨Z3521,(R Z7356 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3741,Z7628,(R Z163 u36 36)⟩,⟨(R u20 Z974 20),Z4643,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1871,(R Z5390 u90 90),Z1871,Z1871⟩,⟨Z2735,Z6788,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),(R Z3973 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R (R Z4816 u76 76) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5715 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6918,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z623,Z4116,Z623,Z623⟩,⟨Z1487,(R Z4944 u90 90),Z1487,Z1487⟩,⟨Z2336,Z5970,Z2336,Z2336⟩,⟨Z3341,Z7242,Z3341,Z3341⟩⟩,⟨⟨Z780,Z4415,Z780,Z780⟩,⟨(R u65 Z1689 65),Z5266,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z6490,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,Z7442,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7503,(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4531,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1738 u36 36),(R Z5294 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2608,(R Z6562 u28 28),Z2608,Z2608⟩⟩,⟨⟨Z289,Z3784,Z7715,Z289⟩,⟨Z1054,(R Z4696 u117 117),Z1054,Z1054⟩,⟨Z1928,(R Z5543 u106 106),Z1928,Z1928⟩,⟨(R u56 Z2885 56),Z6815,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4010 u76 76) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1197 56),(R Z4852 u76 76),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2102 57),(R Z5766 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3123,Z6964,Z3123,Z3123⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4262 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),(R Z5015 u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2423,Z6178,Z2423,Z2423⟩,⟨Z3420,Z7283,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z7567,Z35⟩,⟨Z869,(R Z4566 u106 106),Z869,Z869⟩,⟨(R u100 Z1797 100),(R (R Z5343 u90 90) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2645,Z6719,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z310 7),Z3831,(R Z7746 u28 28),(R u7 Z310 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4745 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,(R Z5598 u106 106),Z1966,Z1966⟩,⟨(R u57 Z2942 57),(R Z6843 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u10 Z462 10),(R (R Z4034 u76 76) u117 117),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2242,(R (R Z5798 u107 107) u117 117),Z2242,Z2242⟩,⟨(R u127 Z3243 127),Z7189,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4289 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1633,Z5049,Z1633,Z1633⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6362 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3456,Z7326,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R Z7593 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4604 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1859 100),(R (R Z5374 u90 90) u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u56 Z2671 56),Z6761,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z331 71),Z3873,(R Z7768 u28 28),(R u71 Z331 71)⟩,⟨Z1126,(R (R Z4786 u76 76) u90 90),Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R Z5628 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z555,(R Z4082 u106 106),Z555,Z555⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z4899 u76 76) u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5833 u117 117),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7220,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4380,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1654,Z5236,Z1654,Z1654⟩,⟨Z2500,Z6422,Z2500,Z2500⟩,⟨Z3528,Z7398,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,Z7638,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z982 20),Z4654,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1883,(R Z5395 u90 90),Z1883,Z1883⟩,⟨(R Z2743 u54 54),Z6793,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z363 71),(R Z3982 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z4820 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2044 56),Z5730,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6923,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z629,Z4199,Z629,Z629⟩,⟨(R Z1497 u125 125),(R (R Z4948 u90 90) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),Z5979,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3355,Z7246,Z3355,Z3355⟩⟩,⟨⟨Z788,(R Z4430 u106 106),Z788,Z788⟩,⟨(R u65 Z1698 65),(R Z5271 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6497,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7449 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7516,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4545,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1750 100),(R Z5308 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,Z6634,Z2613,Z2613⟩⟩,⟨⟨Z293,Z3801,Z7727,Z293⟩,⟨(R Z1073 u117 117),Z4704,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5547 u106 106) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6819 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u10 Z444 10),(R Z4018 u76 76),(R u10 Z444 10),(R u10 Z444 10)⟩,⟨Z1222,(R Z4857 u76 76),Z1222,Z1222⟩,⟨(R u10 Z2145 10),(R Z5772 u106 106),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6976,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z686,(R Z4272 u90 90),Z686,Z686⟩,⟨(R u127 Z1588 127),(R Z5022 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2430 127),(R Z6195 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3427,Z7293,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7579,(R u1 Z39 1)⟩,⟨(R u20 Z878 20),(R (R Z4575 u106 106) u117 117),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u100 Z1847 100),(R Z5347 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2656,Z6723,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z3839,(R Z7752 u28 28),(R u71 Z318 71)⟩,⟨Z1106,(R (R Z4768 u76 76) u90 90),Z1106,Z1106⟩,⟨Z1972,Z5606,Z1972,Z1972⟩,⟨(R u57 Z2946 57),(R Z6847 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4042 u76 76),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4878 u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2248,(R Z5805 u107 107),Z2248,Z2248⟩,⟨(R u127 Z3247 127),Z7197,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4295 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,(R Z5197 u90 90),Z1638,Z1638⟩,⟨(R Z2479 u64 64),Z6386,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3471,Z7334,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3727,Z7603,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 (R u20 Z926 20) 27),Z4622,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u100 Z1863 100),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6770,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z335 7),Z3877,Z7823,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R (R Z4791 u76 76) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z5639 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6904,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z564,Z4091,Z564,Z564⟩,⟨Z1461,Z4929,Z1461,Z1461⟩,⟨(R Z2316 u46 46),(R Z5843 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3317,Z7225,Z3317,Z3317⟩⟩,⟨⟨Z768,Z4391,Z768,Z768⟩,⟨Z1658,Z5241,Z1658,Z1658⟩,⟨Z2504,Z6438,Z2504,Z2504⟩,⟨Z3534,(R Z7413 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,Z7662,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4660 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1894,(R Z5401 u90 90),Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z6797,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z3986 u76 76) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R Z4827 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z5745,Z2058,Z2058⟩,⟨(R Z3092 u64 64),Z6930,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z637,(R Z4214 u106 106),Z637,Z637⟩,⟨(R u126 Z1535 126),Z4973,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),Z5998,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,(R Z7251 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z800,Z4442,Z800,Z800⟩,⟨(R u65 Z1704 65),(R Z5277 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6514,Z2560,Z2560⟩,⟨Z3595,Z7479,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z7492,(R u1 Z7 1)⟩,⟨Z808,(R Z4455 u117 117),Z808,Z808⟩,⟨Z1720,Z5285,Z1720,Z1720⟩,⟨Z2584,Z6530,Z2584,Z2584⟩⟩,⟨⟨Z267,Z3764,(R Z7691 u28 28),Z267⟩,⟨Z1038,Z4674,Z1038,Z1038⟩,⟨Z1919,(R Z5410 u90 90),Z1919,Z1919⟩,⟨(R u56 Z2829 56),Z6804,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z387,(R Z3995 u76 76),Z387,Z387⟩,⟨(R u20 Z1183 20),(R Z4832 u76 76),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u100 Z2074 100),(R (R Z5756 u106 106) u107 107),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3106,(R Z6936 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z649,Z4231,Z649,Z649⟩,⟨Z1553,(R Z5002 u106 106),Z1553,Z1553⟩,⟨Z2401,Z6022,Z2401,Z2401⟩,⟨Z3385,(R Z7256 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7526 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4558 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5333 u90 90),Z1765,Z1765⟩,⟨Z2629,Z6682,Z2629,Z2629⟩⟩,⟨⟨Z298,Z3809,(R Z7738 u28 28),Z298⟩,⟨Z1079,(R (R Z4735 u76 76) u90 90),Z1079,Z1079⟩,⟨Z1953,(R Z5562 u117 117),Z1953,Z1953⟩,⟨(R u57 Z2935 57),Z6832,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u10 Z453 10),(R Z4024 u76 76),(R u10 Z453 10),(R u10 Z453 10)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4863 u76 76) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2196,(R Z5781 u106 106),Z2196,Z2196⟩,⟨(R u126 Z3204 126),(R Z6996 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z700 u74 74),(R (R Z4279 u90 90) u107 107),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨Z1606,(R Z5032 u117 117),Z1606,Z1606⟩,⟨(R u127 Z2443 127),Z6278,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3445,Z7303,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3710,Z7586,(R u10 (R u1 Z44 1) 10)⟩,⟨Z897,(R Z4584 u106 106),Z897,Z897⟩,⟨(R u100 Z1852 100),(R Z5365 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2663,Z6750,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z324 71),Z3860,(R Z7759 u28 28),(R u71 Z324 71)⟩,⟨Z1115,(R (R Z4775 u76 76) u107 107),Z1115,Z1115⟩,⟨Z1977,(R Z5612 u106 106),Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z6857,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4058 u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R u27 Z1362 27) u28 28),(R (R Z4885 u76 76) u117 117),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨Z2258,(R Z5819 u117 117),Z2258,Z2258⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7204,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4300 u90 90) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1643,(R Z5202 u90 90),Z1643,Z1643⟩,⟨Z2485,Z6402,Z2485,Z2485⟩,⟨Z3515,Z7342,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,Z7623,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z969 u91 91),Z4631,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u100 Z1868 100),(R (R Z5385 u90 90) u107 107),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2700 100),(R Z6783 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z340 7),Z3898,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R (R Z4797 u76 76) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5711 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z6911,Z3018,Z3018⟩⟩,⟨⟨Z609,Z4113,Z609,Z609⟩,⟨Z1473,(R Z4941 u90 90),Z1473,Z1473⟩,⟨Z2325,Z5931,Z2325,Z2325⟩,⟨Z3328,Z7239,Z3328,Z3328⟩⟩,⟨⟨Z777,Z4404,Z777,Z777⟩,⟨(R u1 Z1672 1),Z5260,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6462,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7437,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7498,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4514 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),Z5290,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2602,(R Z6554 u28 28),Z2602,Z2602⟩⟩,⟨⟨Z271,Z3780,(R Z7695 u28 28),Z271⟩,⟨Z1047,Z4687,Z1047,Z1047⟩,⟨(R Z1923 u117 117),Z5534,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u127 Z2869 127),Z6811,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4006 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),(R (R Z4849 u76 76) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2089 57),(R Z5762 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3118,Z6960,Z3118,Z3118⟩⟩,⟨⟨Z654,Z4248,Z654,Z654⟩,⟨(R u27 Z1558 27),(R (R Z5012 u106 106) u107 107),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2406,Z6058,Z2406,Z2406⟩,⟨Z3413,Z7270,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,Z7557,(R u65 Z32 65)⟩,⟨Z859,(R Z4562 u106 106),Z859,Z859⟩,⟨(R Z1789 u36 36),(R Z5338 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2637,Z6716,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z305 7),Z3828,(R Z7743 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4742 u76 76) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1960,Z5575,Z1960,Z1960⟩,⟨(R u57 Z2939 57),(R Z6840 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u10 Z459 10),(R Z4031 u76 76),(R u10 Z459 10),(R u10 Z459 10)⟩,⟨(R u57 Z1242 57),(R (R Z4869 u76 76) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R Z5794 u107 107),Z2210,Z2210⟩,⟨(R u126 Z3208 126),Z7026,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z704 u74 74),(R Z4284 u90 90),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5043 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2461,(R Z6310 u28 28),Z2461,Z2461⟩,⟨Z3452,(R Z7322 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R Z7590 u28 28),(R u65 Z65 65)⟩,⟨(R Z913 u84 84),(R Z4600 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1856 100),(R (R Z5369 u90 90) u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u56 Z2667 56),Z6755,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z328 71),Z3864,(R Z7764 u28 28),(R u71 Z328 71)⟩,⟨Z1123,(R (R Z4780 u76 76) u117 117),Z1123,Z1123⟩,⟨(R u7 Z1987 7),(R Z5619 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6869,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u10 Z550 10),Z4070,(R u10 Z550 10),(R u10 Z550 10)⟩,⟨(R (R u27 Z1366 27) u28 28),(R Z4892 u76 76),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨(R Z2267 u36 36),Z5826,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7216,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4308 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1650,(R Z5225 u106 106),Z1650,Z1650⟩,⟨Z2493,(R Z6411 u28 28),Z2493,Z2493⟩,⟨Z3522,(R Z7357 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3750,Z7630,(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z976 20),Z4644,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1873,(R Z5391 u90 90),Z1873,Z1873⟩,⟨Z2738,Z6789,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z344 7),(R Z3974 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R Z4817 u76 76) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z5720 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z6919,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,(R Z4190 u90 90),Z625,Z625⟩,⟨Z1490,(R Z4945 u90 90),Z1490,Z1490⟩,⟨(R Z2342 u125 125),Z5974,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3351,Z7243,Z3351,Z3351⟩⟩,⟨⟨Z782,Z4416,Z782,Z782⟩,⟨(R u65 Z1692 65),(R (R Z5268 u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),(R Z6493 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3575,(R Z7446 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7512 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z4532,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1739 100),Z5296,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2610,(R Z6563 u28 28),Z2610,Z2610⟩⟩,⟨⟨Z290,Z3786,Z7717,Z290⟩,⟨Z1060,Z4701,Z1060,Z1060⟩,⟨Z1931,(R Z5544 u106 106),Z1931,Z1931⟩,⟨(R u56 Z2888 56),Z6816,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4011 u76 76) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1199 20),(R Z4853 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2126 121),(R Z5768 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6965,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z680,(R Z4263 u90 90),Z680,Z680⟩,⟨Z1581,(R Z5016 u106 106),Z1581,Z1581⟩,⟨(R Z2425 u63 63),Z6182,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3422,Z7285,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3679,(R Z7568 u28 28),(R u1 Z36 1)⟩,⟨Z873,(R Z4567 u106 106),Z873,Z873⟩,⟨(R Z1817 u107 107),(R Z5344 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2646,Z6720,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z314 7),Z3833,(R Z7749 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4746 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1968,Z5600,Z1968,Z1968⟩,⟨(R u57 Z2943 57),(R Z6844 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u10 Z464 10),(R (R Z4035 u76 76) u117 117),(R u10 Z464 10),(R u10 Z464 10)⟩,⟨(R u121 Z1279 121),(R (R Z4874 u76 76) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,(R Z5800 u107 107),Z2243,Z2243⟩,⟨(R u127 Z3244 127),Z7191,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4291 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1634,(R Z5052 u117 117),Z1634,Z1634⟩,⟨(R Z2476 u46 46),Z6370,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3458,Z7328,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3724,(R Z7594 u28 28),Z88⟩,⟨Z917,(R (R Z4608 u107 107) u117 117),Z917,Z917⟩,⟨(R u100 Z1860 100),(R (R Z5375 u90 90) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6762,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u71 Z332 71),Z3874,Z7789,(R u71 Z332 71)⟩,⟨Z1127,(R (R Z4788 u76 76) u90 90),Z1127,Z1127⟩,⟨(R u7 Z1995 7),Z5630,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6881,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u10 Z557 10),(R Z4083 u106 106),(R u10 Z557 10),(R u10 Z557 10)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z4921 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2295,Z5838,Z2295,Z2295⟩,⟨(R u126 Z3302 126),Z7222,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4382 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1655,(R Z5237 u106 106),Z1655,Z1655⟩,⟨Z2501,Z6426,Z2501,Z2501⟩,⟨Z3530,Z7407,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R Z7646 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z983 20),Z4655,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1885,(R Z5397 u90 90),Z1885,Z1885⟩,⟨(R Z2744 u54 54),Z6794,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z364 71),(R Z3983 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z4821 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2050 56),Z5736,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z3046 121),Z6925,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,Z4200,Z631,Z631⟩,⟨(R Z1498 u125 125),(R Z4950 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2347 u125 125),Z5986,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,(R Z7248 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z794,(R Z4431 u106 106),Z794,Z794⟩,⟨(R u65 Z1700 65),(R Z5272 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6502,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7450 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7518,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z4547,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1751 100),(R Z5329 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2619,Z6646,Z2619,Z2619⟩⟩,⟨⟨Z294,Z3803,(R Z7734 u28 28),Z294⟩,⟨(R Z1074 u117 117),(R Z4714 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5549 u106 106),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 (R Z2901 u54 54) 56),Z6820,(R u56 (R Z2901 u54 54) 56),(R u56 (R Z2901 u54 54) 56)⟩⟩,⟨⟨(R u10 Z446 10),(R Z4019 u76 76),(R u10 Z446 10),(R u10 Z446 10)⟩,⟨(R Z1229 u84 84),(R (R (R Z4859 u76 76) u106 106) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u10 Z2151 10),(R Z5774 u106 106),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u126 Z3200 126),(R Z6982 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z687,(R (R Z4274 u90 90) u106 106),Z687,Z687⟩,⟨(R u127 Z1589 127),(R Z5023 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2431,Z6245,Z2431,Z2431⟩,⟨Z3430,Z7294,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3692,Z7581,(R u10 (R u1 Z40 1) 10)⟩,⟨(R u20 Z879 20),(R (R Z4576 u106 106) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1848 100),(R (R Z5348 u90 90) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2658,Z6725,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3840,(R Z7753 u28 28),(R u71 Z319 71)⟩,⟨Z1108,(R Z4770 u76 76),Z1108,Z1108⟩,⟨Z1973,(R (R Z5608 u106 106) u107 107),Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z6849,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,(R Z4043 u76 76),Z515,Z515⟩,⟨(R u27 Z1353 27),(R (R Z4879 u76 76) u117 117),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2249,(R (R Z5807 u107 107) u117 117),Z2249,Z2249⟩,⟨(R u127 Z3254 127),Z7198,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4296 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1639,(R (R Z5198 u90 90) u106 106),Z1639,Z1639⟩,⟨(R (R Z2480 u46 46) u64 64),Z6390,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3472,Z7336,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3729,Z7607,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),Z4623,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u100 Z1864 100),(R (R Z5380 u90 90) u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u20 Z2681 20),Z6772,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z336 7),Z3878,Z7834,(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R (R Z4792 u76 76) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5641,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6905,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z571 u28 28),Z4102,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1469 u30 30),Z4931,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),Z5845,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3319,Z7227,Z3319,Z3319⟩⟩,⟨⟨Z770,Z4399,Z770,Z770⟩,⟨Z1659,(R Z5243 u117 117),Z1659,Z1659⟩,⟨Z2505,Z6442,Z2505,Z2505⟩,⟨Z3563,Z7418,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,Z7672,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),Z4665,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1897,(R Z5403 u90 90),Z1897,Z1897⟩,⟨(R (R Z2821 u117 117) u120 120),Z6799,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3987 u76 76) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R Z4828 u76 76) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2061 100),(R Z5748 u117 117),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6931,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z641,(R Z4215 u106 106),Z641,Z641⟩,⟨(R u126 Z1536 126),Z4977,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),Z6001,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,(R Z7252 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z804,Z4446,Z804,Z804⟩,⟨Z1706,(R Z5278 u107 107),Z1706,Z1706⟩,⟨Z2570,Z6515,Z2570,Z2570⟩,⟨Z3596,Z7483,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40258 ok40258)
