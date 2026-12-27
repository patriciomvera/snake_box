import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s38338 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 8191120071929467584550) (lf 90117)) (node (lf 126455045701766) (lf 1035951066443415592) (lf 126455045701766) (lf 126455045701766)) (node (lf 112713566560397) (lf 1026943868799320160) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742797) (lf 1130512371275055172) (lf 7315742797) (lf 7315742797))) (node (node (lf 900799099506311300) (lf 918834388602028086) (lf 122058139566174) (lf 900799099506311300)) (node (lf 91880723694654925561987088) (lf 9150593961442522431532) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406084) (lf 1103489670241091596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 7305604282303086018568) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 1026932874287022156) (lf 14161207443) (lf 14161207443)) (node (lf 105565935550622) (lf 9150485886046581620800) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245001371) (lf 1130494776270176282) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 7969876220142187741192) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 136348771008632) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 109959619362888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 909809595080851478) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138823) (lf 109960223064075) (lf 855775194034716710) (lf 1138823)) (node (lf 1400875) (lf 7527091331768779194412) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1130480481410842632) (lf 7449731143) (lf 7449731143)) (node (lf 17181819056) (lf 138002265931850) (lf 17181819056) (lf 17181819056))) (node (node (lf 13758505101) (lf 1116992772475125814) (lf 972886377069412422) (lf 13758505101)) (node (lf 1499191) (lf 8412580088802280210486) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 1103472078591655956) (lf 14966907031) (lf 14966907031)) (node (lf 69826438225983) (lf 7231862342004387381256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1252017190627065862) (lf 1117009264881107028) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9445602264933595545776) (lf 954868682575216704) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832853197) (lf 1130534358689366042) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 1071931485487693832) (lf 3195173) (lf 3195173))) (node (node (lf 999903581552459926) (lf 954863182198259752) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333745223) (lf 1008918473831350348) (lf 57730333745223) (lf 57730333745223)) (node (lf 125909316706469) (lf 1130534359494672422) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 891797393983979546) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 125351036780555) (lf 909828291207708714) (lf 2483134469)) (node (lf 59926672416805) (lf 7527172396562072010796) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 134702523547656) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 138003608305758) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 105560230330375) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 918834386655871030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 1103466581167652886) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 8781397851398063046664) (lf 3260675) (lf 3260675))) (node (node (lf 14563860617) (lf 1026943869671735392) (lf 14563860617) (lf 14563860617)) (node (lf 15235375299) (lf 9150620994035402981440) (lf 15235375299) (lf 15235375299)) (node (lf 15101321435) (lf 16844980256) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 855760900383555596) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 1116998268757737512) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 9150566961834990714964) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941383) (lf 1130507971886301232) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 111057654333472) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 954857688331354156) (lf 104465953325118) (lf 73735)) (node (lf 846773498580074636) (lf 8043735273822407524396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132995625029) (lf 137997836943368) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800631) (lf 6272568599774962565128) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436088337) (lf 1035937874518523976) (lf 5436088337) (lf 5436088337)) (node (lf 1581245) (lf 1008906379203444790) (lf 1581245) (lf 1581245)) (node (lf 16711885001) (lf 1130511268676403222) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 909828288926007304) (lf 3244301) (lf 3244301))) (node (node (lf 10671579283) (lf 126450951569419) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 8412697192288196706376) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332555800609) (lf 1130507971080994852) (lf 53332555800609) (lf 53332555800609)) (node (lf 3391803) (lf 7305604289999667413014) (lf 3391803) (lf 3391803))) (node (node (lf 125355399856260) (lf 112157300195368) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 8412724223781565628506) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738633) (lf 134704671424600) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 792723701350400036) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 792724800862027814) (lf 155659)) (node (lf 26940786663461) (lf 1035953265466703912) (lf 26940786663461) (lf 26940786663461)) (node (lf 120960038027404) (lf 123153758896224) (lf 120960038027404) (lf 120960038027404)) (node (lf 7315497005) (lf 1103503967650562116) (lf 7315497005) (lf 7315497005))) (node (node (lf 352267) (lf 981884783653765174) (lf 891817186803892286) (lf 352267)) (node (lf 106114751766673) (lf 1026915281496997932) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967054547) (lf 134699570298892) (lf 14967054547) (lf 14967054547)) (node (lf 25502253148) (lf 693629116385280008) (lf 25502253148) (lf 25502253148))) (node (node (lf 1220629) (lf 1117004866834595916) (lf 1220629) (lf 1220629)) (node (lf 12819284126) (lf 8265060184905422045248) (lf 12819284126) (lf 12819284126)) (node (lf 9224371956933029609626) (lf 134702523695130) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 7969885227341442498568) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 918828887084204072) (lf 2080595991) (lf 2080595991)) (node (lf 15503794375) (lf 8412670172889455689804) (lf 15503794375) (lf 15503794375)) (node (lf 15504007363) (lf 1130507971215212582) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 6272640667264605274138) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 136348770959367) (lf 891803991053746214) (lf 1204363)) (node (lf 94569476931722) (lf 819749697295401004) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 1130485978969063432) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 138002266128458) (lf 974947) (lf 974947))) (node (node (lf 13758734477) (lf 900825487919087680) (lf 972886378143219782) (lf 13758734477)) (node (lf 1396180759832092694) (lf 7822320307239519846454) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1108007568621060246) (lf 1103475377126588436) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1720444884026638398) (lf 738665112659066888) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12282159251) (lf 116556688949259) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620096901296) (lf 981890278997311552) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1843421) (lf 137999849668640) (lf 1843421) (lf 1843421)) (node (lf 3309863) (lf 76972793528332) (lf 3309863) (lf 3309863))) (node (node (lf 1297089473536073758) (lf 1035927976698888232) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 57729796874309) (lf 1026932872340865100) (lf 57729796874309) (lf 57729796874309)) (node (lf 134155788124324) (lf 1130507971483648042) (lf 134155788124324) (lf 134155788124324)) (node (lf 3277145) (lf 765702099425329184) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 7113867271) (lf 891806190077001770) (lf 4630814725)) (node (lf 97318390292645) (lf 8486403088396713525292) (lf 97318390292645) (lf 97318390292645)) (node (lf 12470404363979179180050) (lf 1103489669972656136) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1859795) (lf 5534653800828964536328) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 1116998268757737483) (lf 1695879) (lf 1695879)) (node (lf 12953526455) (lf 8265096208204882935862) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 1103472078725873686) (lf 16711950553) (lf 16711950553)) (node (lf 3416479) (lf 7305676339897124077576) (lf 3416479) (lf 3416479))) (node (node (lf 14564139157) (lf 1117015861950873696) (lf 14564139157) (lf 14564139157)) (node (lf 55531042054213) (lf 1116998269160849472) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321375) (lf 138003608223776) (lf 15101321375) (lf 15101321375)) (node (lf 3260721) (lf 909804097522712588) (lf 3260721) (lf 3260721))) (node (node (lf 2751766563) (lf 981894675969933352) (lf 2751766563) (lf 2751766563)) (node (lf 972888033719779464) (lf 1008922871877861460) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108016365720846534) (lf 138000521101360) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424613) (lf 7231871364596804927524) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 1026915279751708679) (lf 1071961177267748926) (lf 1122439)) (node (lf 7449485359) (lf 954857686116761644) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076821) (lf 1103464381473275916) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 7305586267904576503816) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 109960491778120) (lf 11879456905) (lf 11879456905)) (node (lf 4362592303) (lf 9150611981338590085174) (lf 4362592303) (lf 4362592303)) (node (lf 51133398278171) (lf 137998776270870) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162383) (lf 101164197412872) (lf 3162383) (lf 3162383))) (node (node (lf 10403094669) (lf 1117019160754192486) (lf 10403094669) (lf 10403094669)) (node (lf 8412670172896167502018) (lf 8412724213885960978504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517664) (lf 1130512369127571492) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277119) (lf 7305676347593705472022) (lf 3277119) (lf 3277119))) (node (node (lf 30239321546787) (lf 1008922871206674472) (lf 30239321546787) (lf 30239321546787)) (node (lf 981897982156300426) (lf 1026940568922259546) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61030211084331) (lf 1103489673596534846) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359091) (lf 7969849213937586257956) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 909828290939273254) (lf 548883)) (node (lf 57727649128487) (lf 126450951569448) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 1117018059967381604) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324303) (lf 1130514570432561222) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1400971) (lf 1026920777309929483) (lf 891820485338775620) (lf 1400971)) (node (lf 105564995944592) (lf 1116987273641803820) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967054487) (lf 1130525561656688652) (lf 14967054487) (lf 14967054487)) (node (lf 2105589) (lf 891787497707929608) (lf 2105589) (lf 2105589))) (node (node (lf 14295408787) (lf 112159515197516) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028256) (lf 9150503900445091135552) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510321755) (lf 1130511268944838682) (lf 6510321755) (lf 6510321755)) (node (lf 3293467) (lf 909801898499457032) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 1026915279751708712) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 954875279644983372) (lf 1646665) (lf 1646665)) (node (lf 57731139264549) (lf 1130512369261789222) (lf 57731139264549) (lf 57731139264549)) (node (lf 3244369) (lf 7453232287984164061210) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 109960223064104) (lf 8781559997477323096102) (lf 1597587)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 137997836353544) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023669) (lf 138003608223824) (lf 2023669) (lf 2023669))) (node (node (lf 385035) (lf 954868683447631936) (lf 1071967769371410506) (lf 385035)) (node (lf 105015777091735) (lf 900819988146356278) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1130507970007253012) (lf 1777753) (lf 1777753)) (node (lf 2105569) (lf 828753600028393480) (lf 2105569) (lf 2105569))) (node (node (lf 1499287) (lf 1035947770391609434) (lf 1499287) (lf 1499287)) (node (lf 5570601027) (lf 8486511185782886891584) (lf 5570601027) (lf 5570601027)) (node (lf 1826911) (lf 16443179040) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 828753600296828940) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 900825483422728232) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 9150621000632472748108) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616103) (lf 1130514568553513002) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440987) (lf 90166933094432) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 136347495235595) (lf 972878686393663536) (lf 13221568645)) (node (lf 103915728511141) (lf 7822338316140471222316) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 1130514566271811592) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 7010393326728413020168) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 918844284206678088) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 9150539923744552026166) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040025) (lf 1103475377260806166) (lf 2040025) (lf 2040025)) (node (lf 3178761) (lf 828759097586614280) (lf 3178761) (lf 3178761))) (node (node (lf 118759605059732) (lf 1035953267681312868) (lf 118759605059732) (lf 118759605059732)) (node (lf 125907571876035) (lf 9150503904843137646664) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 1103473179177041956) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 81370840039444) (lf 3473717) (lf 3473717))) (node (node (lf 6778331173) (lf 109958276907048) (lf 6778331173) (lf 6778331173)) (node (lf 58829979623499) (lf 1026937270387376212) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720617126) (lf 138001461477438) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424615) (lf 747687705076613156) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122313) (lf 94567328989228) (lf 972886383511928902) (lf 1122313)) (node (lf 4228243495) (lf 8412697176895033917484) (lf 4228243495) (lf 4228243495)) (node (lf 12544200349672429731860) (lf 137998104789004) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2039929) (lf 8191029983444245594120) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1117002668079775816) (lf 1812111379) (lf 1812111379)) (node (lf 4228309039) (lf 1116992771199942710) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 134700241584150) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 855758701360300040) (lf 3293455) (lf 3293455))) (node (node (lf 14832279693) (lf 136347495776267) (lf 14832279693) (lf 14832279693)) (node (lf 8412670172895966150788) (lf 1008916276150272072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095064) (lf 137999715794980) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440961) (lf 891813891356016662) (lf 3440961) (lf 3440961))) (node (node (lf 56628540203047) (lf 1117009263874179112) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 9150621008329054142554) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 138001460625470) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539315) (lf 90166933454884) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 101166210678822) (lf 1138821)) (node (lf 57727112224777) (lf 8456585256) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 126452293779558) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 1130525565549002822) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797105876965343236) (lf 100064618692662) (lf 8191327254005001420868) (lf 9887797105876965343236)) (node (lf 2523172) (lf 7527136373262611120182) (lf 2523172) (lf 2523172)) (node (lf 14967005383) (lf 1130485979774369812) (lf 14967005383) (lf 14967005383)) (node (lf 2007229) (lf 6272631650169745866760) (lf 2007229) (lf 2007229))) (node (node (lf 14295408773) (lf 1026937272333533268) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 8412670166292385923136) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 1103500666297057306) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 8191327221019652587528) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 94566456066088) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 9150566957436944203852) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134568226422340206660) (lf 1103503965637296166) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3342675) (lf 891813891624452122) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409359877) (lf 116557561364520) (lf 1071947978162110502) (lf 1409359877)) (node (lf 24741897609229) (lf 8486367059599694495788) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 1130494775062216712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 1103503968992739416) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 1008911878976176192) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841239) (lf 8043699250522946633782) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 1103500665894404116) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 747672310303211528) (lf 3187075) (lf 3187075))) (node (node (lf 10134659209) (lf 1117012563684425818) (lf 10134659209) (lf 10134659209)) (node (lf 14161584323) (lf 8486529200181396406336) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756454942) (lf 134703328296992) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375405) (lf 855785093665898508) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 1008911876090232872) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 1117004866230616140) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214755541699262988326) (lf 1130525563669954602) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244383) (lf 104465953177632) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074183301) (lf 819749699509993516) (lf 96764003221552) (lf 11074183301)) (node (lf 846773498580123812) (lf 8486421102795223040044) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569923) (lf 1130522262853320712) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 7305577260705321746440) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 981894679258415176) (lf 2214731785) (lf 2214731785)) (node (lf 172627486654490) (lf 9150566945342316298294) (lf 172627486654490) (lf 172627486654490)) (node (lf 136903762026697) (lf 138001058545686) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 792708308187611144) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1117018059967332363) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 8412670170690432434248) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690018385) (lf 1130500274499485732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 909808495569223700) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565637) (lf 981896874993221672) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 1035944470984310868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498665) (lf 134703731900490) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391851) (lf 7453250307880231714852) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205152082650513412) (lf 94567329153068) (lf 111063023288394) (lf 9740205152082650513412)) (node (lf 35737416622125) (lf 981879285223211052) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 1130494775330652172) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307046488) (lf 6272586614173472079880) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10403094675) (lf 954875280517398604) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672815) (lf 8043681241621995257920) (lf 69823216672815) (lf 69823216672815)) (node (lf 12765561280206010400794) (lf 137999044313114) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227925) (lf 8781505937789120135176) (lf 3227925) (lf 3227925))) (node (node (lf 120958896783500) (lf 8456585227) (lf 120958896783500) (lf 120958896783500)) (node (lf 12027628456416746422278) (lf 1026930674659786824) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 140752589652184) (lf 134701181108260) (lf 140752589652184) (lf 140752589652184)) (node (lf 3342661) (lf 855766397941694486) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120685952419553286) (lf 119853881704488) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 1117012562812010586) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535279146) (lf 134702925938750) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3424633) (lf 1071946878650482724) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 828759099599880230) (lf 155653)) (node (lf 1035927981061849222) (lf 123152416636968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 9150621011627589025888) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742765) (lf 134703328395332) (lf 7315742765) (lf 7315742765))) (node (node (lf 1138699) (lf 918834388870463542) (lf 130854232637544) (lf 1138699)) (node (lf 11215841098488869093392) (lf 1008900882987483180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834406036) (lf 1130512367516958732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410180837560) (lf 7453178234893030866952) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12013756563) (lf 1035940073541779532) (lf 12013756563) (lf 12013756563)) (node (lf 12886466742) (lf 900825487046672448) (lf 12886466742) (lf 12886466742)) (node (lf 120410684874907) (lf 1103475377529241626) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 882780300735184904) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 819749693805658152) (lf 2214846487) (lf 2214846487)) (node (lf 13490512067) (lf 1117002667207360584) (lf 13490512067) (lf 13490512067)) (node (lf 15504023779) (lf 1130500274633703462) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 82470352060438) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 112159246352395) (lf 8191210143922015158310) (lf 1204359)) (node (lf 7181017131) (lf 7822239236948668891180) (lf 7181017131) (lf 7181017131)) (node (lf 7449862223) (lf 1103463281693196296) (lf 7449862223) (lf 7449862223)) (node (lf 1949872) (lf 1130522267282505802) (lf 1949872) (lf 1949872))) (node (node (lf 112711552868493) (lf 100064618856502) (lf 999907975236288582) (lf 112711552868493)) (node (lf 34638307581975) (lf 8486367065097252634678) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716375) (lf 1130493676355878932) (lf 16577716375) (lf 16577716375)) (node (lf 1720444884563640414) (lf 7305649318299359805448) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1252030384766599174) (lf 1117009263874179083) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1153027620231151800) (lf 8265123235300205346880) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810651) (lf 134701180551200) (lf 1810651) (lf 1810651)) (node (lf 3162407) (lf 7305586270103599759372) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293649) (lf 981884780365135912) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964745) (lf 9150593979034708475980) (lf 48933166964745) (lf 48933166964745)) (node (lf 134155788370116) (lf 1130500274902138922) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539285) (lf 891797395594592282) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 125353654517800) (lf 972878685991010346) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 7822320301741961707564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 138001058430984) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 1130534363252768862) (lf 2056419) (lf 2056419))) (node (node (lf 1302667) (lf 105560230330379) (lf 1302667) (lf 1302667)) (node (lf 9076626847213796245654) (lf 9150503894947532996662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 1130488178931875862) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 828755799051681800) (lf 3318163) (lf 3318163))) (node (node (lf 14564139159) (lf 1035951068658057312) (lf 14564139159) (lf 14564139159)) (node (lf 1613893) (lf 1035933475868033088) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 134704670638112) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 7969876222341210996748) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 105561572507688) (lf 12013887651) (lf 12013887651)) (node (lf 118760746303684) (lf 981901275455766612) (lf 118760746303684) (lf 118760746303684)) (node (lf 135805726941351) (lf 1103489672657010736) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 6979977248) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 972881985465417790) (lf 188423)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 51132995624981) (lf 1103512759717183496) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 828744803935240200) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 1035937872303685643) (lf 5436219409) (lf 5436219409)) (node (lf 1548461) (lf 9150593966940080570422) (lf 1548461) (lf 1548461)) (node (lf 1794139) (lf 1130512368188047382) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 101164197216264) (lf 3260685) (lf 3260685))) (node (node (lf 14698143899) (lf 126453166194790) (lf 14698143899) (lf 14698143899)) (node (lf 117111747289221) (lf 981894677043822664) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332555735073) (lf 1103489671851704356) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440955) (lf 8191048005539336503318) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 1117004865827602472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 1008926170412744794) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500738601) (lf 134705074077790) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309935) (lf 855785095276511268) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 855785095410728998) (lf 286731)) (node (lf 22542605918217) (lf 125351439925288) (lf 22542605918217) (lf 22542605918217)) (node (lf 990904631520952460) (lf 1117015861346893920) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 1130525565414785092) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 1008906381149601846) (lf 104460584615998) (lf 614411)) (node (lf 12953460909) (lf 1035922479409578028) (lf 12953460909) (lf 12953460909)) (node (lf 14564352199) (lf 137998105182220) (lf 14564352199) (lf 14564352199)) (node (lf 2105595) (lf 738665108095631368) (lf 2105595) (lf 2105595))) (node (node (lf 5704425477) (lf 1117004865827602443) (lf 5704425477) (lf 5704425477)) (node (lf 1581121) (lf 8412634137495366893632) (lf 1581121) (lf 1581121)) (node (lf 9224362949183415074970) (lf 138001058578458) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 8191246156226359771144) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 954857684640038952) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 8486457149184428113996) (lf 15503777987) (lf 15503777987)) (node (lf 15504007331) (lf 1103489671985922086) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 828753601236353050) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 94567328481320) (lf 7969885243834116915238) (lf 1335435)) (node (lf 11544125578) (lf 819749698637578284) (lf 11544125578) (lf 11544125578)) (node (lf 14966972615) (lf 1103466580228128776) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 1130534361910591562) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 918839886428602432) (lf 999907975907491910) (lf 7527046280383705464964)) (node (lf 1396180759362191382) (lf 8043681236124437119030) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1108004269683425430) (lf 1130496974890811412) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2105593) (lf 8781388844198808289288) (lf 2105593) (lf 2105593))) (node (node (lf 1237139) (lf 1008926172358901850) (lf 1237139) (lf 1237139)) (node (lf 1597507) (lf 9150566950839874437184) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 134701583253536) (lf 14832804045) (lf 14832804045)) (node (lf 3408169) (lf 7010501415318493364236) (lf 3408169) (lf 3408169))) (node (node (lf 10625756967207516225552) (lf 100062672109608) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120437257) (lf 9150611993433217990732) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1103489672254357546) (lf 1892455) (lf 1892455)) (node (lf 3342681) (lf 882795691481792544) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9463472261) (lf 7113867275) (lf 891806191687614506) (lf 9463472261)) (node (lf 103915728511147) (lf 900814490588217388) (lf 103915728511147) (lf 103915728511147)) (node (lf 1745107) (lf 1130511267736879112) (lf 1745107) (lf 1745107)) (node (lf 1859763) (lf 5682227753418909384712) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 1116998270033264704) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 8412670160794827784246) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843417) (lf 1130493676490096662) (lf 1843417) (lf 1843417)) (node (lf 3449251) (lf 7453250292487068925960) (lf 3449251) (lf 3449251))) (node (node (lf 14564139145) (lf 1117015860944044043) (lf 14564139145) (lf 14564139145)) (node (lf 55531042086981) (lf 8412634141893413404744) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 16442523680) (lf 14967070927) (lf 14967070927)) (node (lf 3375413) (lf 76972793921548) (lf 3375413) (lf 3375413))) (node (node (lf 6778298403) (lf 1008916274136809512) (lf 6778298403) (lf 6778298403)) (node (lf 118760746303624) (lf 9150593983432754987092) (lf 118760746303624) (lf 118760746303624)) (node (lf 1108016365720846502) (lf 1130525564072607792) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457381) (lf 7305658340891777351716) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 1026915282100977708) (lf 891820490707484740) (lf 1237127)) (node (lf 3154468903) (lf 9150539918246993887276) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1130485979237498892) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 7453160220494521352200) (lf 2023655) (lf 2023655))) (node (node (lf 96766755176584) (lf 1117002666804314119) (lf 96766755176584) (lf 96766755176584)) (node (lf 8523358271) (lf 1026920779055136822) (lf 8523358271) (lf 8523358271)) (node (lf 51133398212635) (lf 1103500666028621846) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 7231979435594699227144) (lf 3211535) (lf 3211535))) (node (node (lf 12684845205) (lf 126452897923174) (lf 12684845205) (lf 12684845205)) (node (lf 7822338331541218279556) (lf 8486511190180933402696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025212121) (lf 1103492970386636836) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 765694407004733462) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 1026937269984591912) (lf 30239724216359) (lf 30239724216359)) (node (lf 981896882577490058) (lf 9150612001129799385178) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 59930565173323) (lf 1130511271360757822) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391859) (lf 891802891542118436) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 101166210482214) (lf 548899)) (node (lf 57727112241161) (lf 1117019159478976552) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465223) (lf 125352782151780) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 134703462613062) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1663115) (lf 1035927978913873974) (lf 909834882237677636) (lf 1663115)) (node (lf 12282388643) (lf 94566456573996) (lf 12282388643) (lf 12282388643)) (node (lf 16577667271) (lf 134699570495500) (lf 16577667271) (lf 16577667271)) (node (lf 2105565) (lf 74772159660040) (lf 2105565) (lf 2105565))) (node (node (lf 14295408787) (lf 981901276328181844) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047604256) (lf 918839885556187200) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241869909) (lf 1130512368456482842) (lf 6241869909) (lf 6241869909)) (node (lf 3326235) (lf 972852292208951304) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 1035922479140667432) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 8265123241897275113548) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930162520133) (lf 1130514568285077542) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260753) (lf 8191102050933888303130) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597603) (lf 109960491499560) (lf 91266445082662) (lf 1597603)) (node (lf 26941055131685) (lf 8043645201829859950636) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1103472077786349576) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056437) (lf 16442523728) (lf 2056437) (lf 2056437))) (node (node (lf 385055) (lf 981890281211904064) (lf 118754235842640) (lf 385055)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1130512368053829652) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105537) (lf 7010510420318724866056) (lf 2105537) (lf 2105537))) (node (node (lf 10671546515) (lf 119856096428122) (lf 10671546515) (lf 10671546515)) (node (lf 5033746499) (lf 1008911876761583680) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 16845832224) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 7305658327697637818380) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 918839882200645672) (lf 2886000675) (lf 2886000675)) (node (lf 57730333810761) (lf 1035940072937799756) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273252903) (lf 138000118448170) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 101166210138144) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000375941) (lf 136348770959400) (lf 101166881767472) (lf 10000375941)) (node (lf 97318390243469) (lf 8043699245025388494892) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 134699301863432) (lf 1794259) (lf 1794259)) (node (lf 2007269) (lf 7305541231908302716936) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 918844284475113544) (lf 2214731789) (lf 2214731789)) (node (lf 4228210715) (lf 954863185017077814) (lf 4228210715) (lf 4228210715)) (node (lf 123709622493385) (lf 1130496975025029142) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 7010555456314998652936) (lf 3211529) (lf 3211529))) (node (node (lf 972878684649324680) (lf 1035953265466703883) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125907840311491) (lf 918844283602698312) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690051161) (lf 1130494776941264932) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506485) (lf 828753600833699860) (lf 3506485) (lf 3506485))) (node (node (lf 6778363941) (lf 1117002666804314152) (lf 6778363941) (lf 6778363941)) (node (lf 58829979639883) (lf 9150611997831264501844) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870067985174806694) (lf 134703329247300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 8781397866791225835556) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740061023700435124228) (lf 1116987273641295883) (lf 108864000032838) (lf 9740061023700435124228)) (node (lf 7449468967) (lf 8486484153190006341676) (lf 7449468967) (lf 7449468967)) (node (lf 12544182333624451366932) (lf 1103472078054785036) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1693419988264484952) (lf 675614717875765256) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5570207763) (lf 109960223506504) (lf 5570207763) (lf 5570207763)) (node (lf 8523341879) (lf 100064014712886) (lf 8523341879) (lf 8523341879)) (node (lf 12765570287955625001034) (lf 137998776467478) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 7969849198544423469064) (lf 3326223) (lf 3326223))) (node (node (lf 103364428988556) (lf 136348770959466) (lf 103364428988556) (lf 103364428988556)) (node (lf 8412670172896167501956) (lf 8486529204579442917448) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214564942040) (lf 1103500666968145956) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522881) (lf 909828289865531414) (lf 3522881) (lf 3522881))) (node (node (lf 88858040197222780681601030) (lf 116556688949288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162635) (lf 1035947769519194202) (lf 59928820162635) (lf 59928820162635)) (node (lf 58830516477995) (lf 1103500668712976446) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 8191327236412815376420) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1071957877524906022) (lf 1204357)) (node (lf 57727649128457) (lf 136347898544168) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 1117019159881777254) (lf 6375989323) (lf 6375989323)) (node (lf 16040902862) (lf 134703462809670) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017446539126980612) (lf 100062672109579) (lf 8781623064364780814404) (lf 81000834017446539126980612)) (node (lf 2523156) (lf 7822284278442500816950) (lf 2523156) (lf 2523156)) (node (lf 14967005335) (lf 1130488178797658132) (lf 14967005335) (lf 14967005335)) (node (lf 1810621) (lf 6493992579054663139336) (lf 1810621) (lf 1810621))) (node (node (lf 14295408773) (lf 1026937272601968724) (lf 14295408773) (lf 14295408773)) (node (lf 106115557171377) (lf 8486457142587358347328) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241820749) (lf 1130522264061280282) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 972852293282758664) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 864791188308672552) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 981896877409255500) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134568226422340206628) (lf 1130525563401519142) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391829) (lf 972878684917268506) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 119856096297000) (lf 7453277332776530870314) (lf 2483101701)) (node (lf 59926403964965) (lf 864785693569187884) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396644407632502292496) (lf 1103475376321282056) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056439) (lf 1130525566756962392) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 1026926274868150283) (lf 1187979) (lf 1187979)) (node (lf 100617327796375) (lf 8265060179407863906358) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054346960968) (lf 1130525562193559572) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3195139) (lf 7969741112153366380552) (lf 3195139) (lf 3195139))) (node (node (lf 12416376981) (lf 119855828156506) (lf 12416376981) (lf 12416376981)) (node (lf 15235326147) (lf 1026926275271098432) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424664121374) (lf 138001997414432) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391789) (lf 909828289194442764) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 1026926274868150312) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 8265123246295321624660) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526599) (lf 134701583761450) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 12348882976) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221666949) (lf 864785695783780396) (lf 972874283515314224) (lf 13221666949)) (node (lf 792728653582860428) (lf 918828889097732140) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 1103503963624030216) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 666607517010395144) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 1008916274136809479) (lf 3288473609) (lf 3288473609)) (node (lf 21072527386) (lf 981884782781349942) (lf 21072527386) (lf 21072527386)) (node (lf 136904298930377) (lf 1103486372377247766) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 855785093397463048) (lf 3326217) (lf 3326217))) (node (node (lf 6107160603) (lf 1117018061242564708) (lf 6107160603) (lf 6107160603)) (node (lf 112713432342661) (lf 8486457146985404858440) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690018337) (lf 134702523777060) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 81370840432660) (lf 3424567) (lf 3424567))) (node (node (lf 94569074278532) (lf 1008918473160097832) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385855918090) (lf 1117009263874359380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500755017) (lf 138002266783818) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441003) (lf 828759099465662500) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205152083120300038) (lf 864791193073483830) (lf 118759604551760) (lf 9740205152083120300038)) (node (lf 35737416622121) (lf 8412724198492798189612) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237829) (lf 134702523580428) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315284696) (lf 828747002958528520) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013707411) (lf 981896878281670732) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 8265042170506912530496) (lf 69823216672799) (lf 69823216672799)) (node (lf 12765570287405265141786) (lf 1103472078994309146) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 7305793433487435923464) (lf 3277077) (lf 3277077))) (node (node (lf 990895282450497676) (lf 9329164394) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 98531217785703672605851654) (lf 9150620998433449492552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 137999715991588) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 8191210135125922136086) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120685952352403462) (lf 1117012562409111592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 8486529217773582450784) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355929156955920744490) (lf 138001460822078) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3449251) (lf 828755801064947750) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 7305703377987562766374) (lf 286725)) (node (lf 126456052375686) (lf 1117015860944044072) (lf 126456052375686) (lf 126456052375686)) (node (lf 120960038027460) (lf 1035951068054077536) (lf 120960038027460) (lf 120960038027460)) (node (lf 7315693645) (lf 138001863278660) (lf 7315693645) (lf 7315693645))) (node (node (lf 106507) (lf 954863185621057590) (lf 7969876249829001691198) (lf 106507)) (node (lf 11215908654132681342992) (lf 1026915280154820652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 1103492968776024076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056411) (lf 693629114774667272) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 1035940073810214988) (lf 14161240211) (lf 14161240211)) (node (lf 12886466718) (lf 7822338327135587500096) (lf 12886466718) (lf 12886466718)) (node (lf 9224371956933029675210) (lf 1130496975293464602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 7453376393276635529224) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 864785690750451752) (lf 4228128799) (lf 4228128799)) (node (lf 13893181639) (lf 8043735291414593568844) (lf 13893181639) (lf 13893181639)) (node (lf 15369789635) (lf 134702523793446) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 972859989864153110) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 119856096296967) (lf 882796791798988838) (lf 1335431)) (node (lf 7181033515) (lf 8264961094718503436332) (lf 7181033515) (lf 7181033515)) (node (lf 13893198023) (lf 1130484879457419272) (lf 13893198023) (lf 13893198023)) (node (lf 17181819056) (lf 1130525565817438282) (lf 17181819056) (lf 17181819056))) (node (node (lf 11610988677) (lf 900825483422728199) (lf 108858631127110) (lf 11610988677)) (node (lf 65425170161687) (lf 864791191127326774) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108007568621060294) (lf 1103473178103300116) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1720444884563640382) (lf 738665111048454152) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1252030385236402182) (lf 1117009265149542484) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1153027620231151792) (lf 8412697187890150195264) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101305045) (lf 137999715434528) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 675616916899020812) (lf 3227943) (lf 3227943))) (node (node (lf 1297071879269629968) (lf 1008906378532012072) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 57729259986953) (lf 1008918475173527628) (lf 57729259986953) (lf 57729259986953)) (node (lf 134155788370084) (lf 134702523826218) (lf 134155788370084) (lf 134155788370084)) (node (lf 3178841) (lf 972862188887408666) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483200005) (lf 126450682626059) (lf 101166479114282) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 8265042159511796252716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933443) (lf 1103486371437723656) (lf 5704933443) (lf 5704933443)) (node (lf 2056403) (lf 134706147213416) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 105562445267008) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 918834387998048310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777877) (lf 134700240994326) (lf 1777877) (lf 1777877)) (node (lf 3326211) (lf 7010528434717234380808) (lf 3326211) (lf 3326211))) (node (node (lf 12416360585) (lf 1035951066443415563) (lf 12416360585) (lf 12416360585)) (node (lf 46734412161093) (lf 1116998268758081600) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195679) (lf 138003205521440) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 891789697402585100) (lf 3211569) (lf 3211569))) (node (node (lf 15235113123) (lf 918844280247222312) (lf 15235113123) (lf 15235113123)) (node (lf 972888033719779464) (lf 8412724220483030745172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407143297191) (lf 1130512369932877872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 1008900883591462956) (lf 999903583229689918) (lf 319495)) (node (lf 3288719399) (lf 8412670155297269645356) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 1130534357481406472) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 7010438362724686807048) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 1035937874786959432) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 1008906380545622070) (lf 1564735) (lf 1564735)) (node (lf 52233044189259) (lf 1103492969447112726) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293453) (lf 972878683709308936) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 1117019160485757030) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311429) (lf 9150566955237920948296) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332287299617) (lf 1130511269615927332) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473723) (lf 7231862349700968775702) (lf 3473723) (lf 3473723))) (node (node (lf 125355869642884) (lf 112158642372648) (lf 125355869642884) (lf 125355869642884)) (node (lf 8043708269824413548682) (lf 9150593986731289870426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731139051561) (lf 138003608961118) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342703) (lf 101166076461092) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 882806693175001126) (lf 548875)) (node (lf 57727112241189) (lf 1117018059967332392) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960037978252) (lf 9150621013826612281444) (lf 120960037978252) (lf 120960037978252)) (node (lf 69826438324327) (lf 134703328591940) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155211) (lf 1008906381418037302) (lf 891820483728162884) (lf 1155211)) (node (lf 11879686289) (lf 9150620983040286703660) (lf 11879686289) (lf 11879686289)) (node (lf 14967054535) (lf 1103500665357533196) (lf 14967054535) (lf 14967054535)) (node (lf 2056413) (lf 747672307484590088) (lf 2056413) (lf 2056413))) (node (node (lf 1243039678052057092) (lf 1117004867103031372) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356162593) (lf 8486421113790339317824) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224371956382669815962) (lf 1103486372645683226) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 891787499989942280) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 981879282806915112) (lf 6375596059) (lf 6375596059)) (node (lf 15503843527) (lf 954875278302806092) (lf 15503843527) (lf 15503843527)) (node (lf 1035953273856082082) (lf 1130511269750145062) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 7010510430214329516058) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 100064886702120) (lf 891803992664358950) (lf 1597579)) (node (lf 94569476931722) (lf 7379562415175108132908) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 1130488177992351752) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 134704670638160) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 954868683179196480) (lf 111057654382666) (lf 385041)) (node (lf 101717107957927) (lf 8265042165009354391606) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568620961942) (lf 134702523645972) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17249018081) (lf 6272640657369000624136) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282224791) (lf 1008926172627337306) (lf 12282224791) (lf 12282224791)) (node (lf 4765294659) (lf 981890280339488832) (lf 4765294659) (lf 4765294659)) (node (lf 1810645) (lf 138000118136864) (lf 1810645) (lf 1810645)) (node (lf 3457321) (lf 7305649320498383061004) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 1116992771199516712) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 1026932873683042380) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273482311) (lf 1130511270018580522) (lf 57731273482311) (lf 57731273482311)) (node (lf 3359067) (lf 90165322481696) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 9329000488) (lf 909820590197129258) (lf 10000343173)) (node (lf 97318390292621) (lf 9150485875051465343020) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1103490769484300296) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 6272523563778688778248) (lf 1728691) (lf 1728691))) (node (node (lf 927828394321723526) (lf 105562176995392) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 16711622839) (lf 8486457137089800208438) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1103473178237517846) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 765686708812726280) (lf 3547567) (lf 3547567))) (node (node (lf 101165137297544) (lf 1117015862219309152) (lf 101165137297544) (lf 101165137297544)) (node (lf 46734412128261) (lf 8486421118188385828936) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070879) (lf 16845176864) (lf 14967070879) (lf 14967070879)) (node (lf 3391797) (lf 675621314945531924) (lf 3391797) (lf 3391797))) (node (node (lf 3020234789) (lf 1026930672914726952) (lf 3020234789) (lf 3020234789)) (node (lf 118760746287240) (lf 1008922873220038740) (lf 118760746287240) (lf 118760746287240)) (node (lf 1071983720075411622) (lf 138000521297968) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506533) (lf 747687703466000420) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 1026915282369413164) (lf 107764488405060) (lf 1368199)) (node (lf 4228243499) (lf 954857687458938924) (lf 4228243499) (lf 4228243499)) (node (lf 51132995510293) (lf 1130488178260787212) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 675614716265152520) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1117002667811340360) (lf 1204243) (lf 1204243)) (node (lf 35738356211759) (lf 9150620988537844842550) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909905995) (lf 1103503964563554326) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 7305766411889671651336) (lf 3244303) (lf 3244303))) (node (node (lf 12684845197) (lf 126452293746699) (lf 12684845197) (lf 12684845197)) (node (lf 8412634141899923931268) (lf 1008916274808094792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490649) (lf 1130514568150859812) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 792716004769005590) (lf 3375425) (lf 3375425))) (node (node (lf 56628540153895) (lf 1035944469373550632) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 1026940570264436826) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 59930565173291) (lf 1130512370872401982) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424627) (lf 891802893152731172) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 972878685722574886) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 126452293746728) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 1117018060370149476) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 138001997496390) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 1035927979182309430) (lf 7969903274725300846660) (lf 1155085)) (node (lf 12282388627) (lf 1116987274044571692) (lf 12282388627) (lf 12282388627)) (node (lf 14564253847) (lf 1103512759985618956) (lf 14564253847) (lf 14564253847)) (node (lf 2105533) (lf 74773770272776) (lf 2105533) (lf 2105533))) (node (node (lf 1220741) (lf 1008922873824018516) (lf 1220741) (lf 1220741)) (node (lf 175926222913568) (lf 8043735284817523802176) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241869901) (lf 1130514567479771162) (lf 6241869901) (lf 6241869901)) (node (lf 3178785) (lf 999873890375827464) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 94565113888808) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 8412697194487219961932) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930430971941) (lf 137999850012710) (lf 59930430971941) (lf 59930430971941)) (node (lf 3342673) (lf 7010528444612839030810) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 112159514787880) (lf 972868785957175334) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 8265006130714777223212) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 1130493675550572552) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007267) (lf 16845176912) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 1008911878707740736) (lf 122052770775120) (lf 647199)) (node (lf 135802102669479) (lf 900819989488533558) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 1130514567077117972) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 7305658325498614562824) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159251) (lf 1117012562409111559) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 9150593972437638709312) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701903) (lf 134702925594656) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260715) (lf 747674509326467084) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 954868679756480552) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 1117004865827848268) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 1103500667370799146) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539291) (lf 91264834125856) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074117765) (lf 8456044555) (lf 891809488611885104) (lf 11074117765)) (node (lf 103915728511117) (lf 8265060173910305767468) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 137997836746760) (lf 1728707) (lf 1728707)) (node (lf 2007253) (lf 630578719991365640) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 954873081225707592) (lf 3288473613) (lf 3288473613)) (node (lf 21072691242) (lf 8412697182392592056374) (lf 21072691242) (lf 21072691242)) (node (lf 136904298930389) (lf 1130500273559961622) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 7305703361494888349704) (lf 3227913) (lf 3227913))) (node (node (lf 118759605059720) (lf 125353654567012) (lf 118759605059720) (lf 118759605059720)) (node (lf 125908377182403) (lf 8043735289215570313288) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690051153) (lf 1103475378200330276) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522869) (lf 891794095449096212) (lf 3522869) (lf 3522869))) (node (node (lf 88255274378863047984037892) (lf 109959619084328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979607107) (lf 1026937271729553492) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755045) (lf 134703463465030) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539303) (lf 6494019616045590200356) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9740205138888510980100) (lf 1116987274916986924) (lf 1071965575314260038) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 981879283881033772) (lf 7449600047) (lf 7449600047)) (node (lf 12544200348022960848916) (lf 1130493675819008012) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716307161192) (lf 6051225685288554807304) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1812127763) (lf 109959619084299) (lf 1812127763) (lf 1812127763)) (node (lf 8523341871) (lf 1116992771602710582) (lf 8523341871) (lf 8523341871)) (node (lf 12765570287955625000986) (lf 1130534358420930582) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178773) (lf 8191210127429340741640) (lf 3178773) (lf 3178773))) (node (node (lf 120956615032972) (lf 8456585223) (lf 120956615032972) (lf 120956615032972)) (node (lf 1630279) (lf 1026930673317609544) (lf 1630279) (lf 1630279)) (node (lf 140752589668572) (lf 1103503965503078436) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 101165136936982) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 1008926169741606952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 1117012562409242714) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475786) (lf 1130522266477199422) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375481) (lf 8781623046772594769956) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 7305766428382346068006) (lf 1335429)) (node (lf 10920688686960707141640) (lf 7084369473998944649260) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7449731147) (lf 136347898544234) (lf 7449731147) (lf 7449731147)) (node (lf 17248936113) (lf 138001997692998) (lf 17248936113) (lf 17248936113))) (node (node (lf 9887797121270329483274) (lf 100064887128118) (lf 909835983359918150) (lf 9887797121270329483274)) (node (lf 20669825044) (lf 8043645207327418089526) (lf 20669825044) (lf 20669825044)) (node (lf 14161600663) (lf 134700106776596) (lf 14161600663) (lf 14161600663)) (node (lf 1153058959936684220) (lf 828752500516749320) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1237015) (lf 1035944469373550603) (lf 1237015) (lf 1237015)) (node (lf 141300197695665) (lf 954868681233039424) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305051) (lf 1130525562596212762) (lf 15101305051) (lf 15101305051)) (node (lf 3326241) (lf 8781623031379431981064) (lf 3326241) (lf 3326241))) (node (node (lf 14966579351) (lf 900819985864507432) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 8412724216084984234060) (lf 57729796874311) (lf 57729796874311)) (node (lf 13134568224772871192612) (lf 134701315325990) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3424597) (lf 7453340374375221149722) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 123154362794024) (lf 855785095679164458) (lf 4630585349)) (node (lf 59926403964941) (lf 9150449846254446313516) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396644407632502259728) (lf 1130496974085505032) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 134704670769240) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 1026926277485690944) (lf 1187975) (lf 1187975)) (node (lf 105015642742935) (lf 8412634131997808754742) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248956297288) (lf 134700107366420) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3227907) (lf 8191102041038283653128) (lf 3227907) (lf 3227907))) (node (node (lf 14563860629) (lf 119856096591962) (lf 14563860629) (lf 14563860629)) (node (lf 13624729795) (lf 9150611986836148224064) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357932668928030) (lf 138002265882656) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3440941) (lf 972878683977744396) (lf 3440941) (lf 3440941))) (node (node (lf 11476983971) (lf 1035933474257109032) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 8412697198885266473044) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526567) (lf 138000118644778) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 108857020432416) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 900814492534374444) (lf 891817192172601406) (lf 13221798021)) (node (lf 846773498580123788) (lf 9150503889449974857772) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1744981) (lf 1130525561388253192) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 666607518621007880) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 1008916276754251848) (lf 5435957257) (lf 5435957257)) (node (lf 172627486654490) (lf 8412724203990356328502) (lf 172627486654490) (lf 172627486654490)) (node (lf 15101272265) (lf 1130507970141470742) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 882806691161735176) (lf 3178765) (lf 3178765))) (node (node (lf 6107127827) (lf 125352782102539) (lf 6107127827) (lf 6107127827)) (node (lf 125908377215173) (lf 9150539933640156676168) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332689952801) (lf 138001058660388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 972858890352525332) (lf 3522871) (lf 3522871))) (node (node (lf 125355869642914) (lf 1026932871938015272) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385788735498) (lf 116556689129556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 16443179088) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457387) (lf 7231916400593078714404) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13490004101) (lf 864791188308672523) (lf 12348883024) (lf 13490004101)) (node (lf 35737416605737) (lf 8486511174787770613804) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 138001058463756) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410315284664) (lf 7010456377123196321800) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161191059) (lf 1008918475777507404) (lf 14161191059) (lf 14161191059)) (node (lf 96114251527134608588390430) (lf 8412616123096857378880) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610379350219) (lf 1130493676758532122) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 7453367386077380771848) (lf 3162391) (lf 3162391))) (node (node (lf 120958896734348) (lf 136348502573176) (lf 120958896734348) (lf 120958896734348)) (node (lf 12027736542807803314182) (lf 1035937873914544200) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6913040483) (lf 1103512761596231716) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 891795194960723990) (lf 3211591) (lf 3211591))) (node (node (lf 127005875298467) (lf 119855223881768) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947140) (lf 1026943867457142880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164155175485482) (lf 1130534361105285182) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473785) (lf 7010528451209908797478) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 8191147093527231856678) (lf 548869)) (node (lf 1035927981061849222) (lf 123153758814248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713499443340) (lf 1117015860944126048) (lf 112713499443340) (lf 112713499443340)) (node (lf 7315693613) (lf 1103500669115629636) (lf 7315693613) (lf 7315693613))) (node (node (lf 221195) (lf 954863185889493046) (lf 891817185193279550) (lf 221195)) (node (lf 11215908654132681310224) (lf 9150611975841031946284) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002017000365523092) (lf 1130514566540247052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 893021) (lf 8191047997842755108872) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 112159515033676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565935550622) (lf 8043699256020504772672) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956933029675162) (lf 1130500273828397082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 891787498379329544) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 900814488306286632) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 8265096220299510841420) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789603) (lf 138001058676774) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 6272631660065350516762) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 123154362793995) (lf 7453376409769309945894) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 8412535047308448284716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1103464381204840456) (lf 14966972619) (lf 14966972619)) (node (lf 2097328) (lf 134703731245130) (lf 2097328) (lf 2097328))) (node (node (lf 13758472325) (lf 900825487650652224) (lf 8191327255104513048646) (lf 13758472325)) (node (lf 1396180759832092710) (lf 9150449851752004452406) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 999917878626533526) (lf 1130494775867523092) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1720444884563509310) (lf 8191093033839028895752) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256632915856606773254) (lf 116557293273172) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620231119024) (lf 8486484164185122619456) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305037) (lf 134701314785312) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 6125012663782550487052) (lf 3260711) (lf 3260711))) (node (node (lf 1297089471455674384) (lf 1026920777309929512) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 48933703852101) (lf 8486529206778466173004) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099004218327990436) (lf 138001058709546) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227993) (lf 747687700647411744) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630683653) (lf 126453166161960) (lf 7453340383171314171946) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 8412616112101741101100) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704933395) (lf 1130507969201946632) (lf 5704933395) (lf 5704933395)) (node (lf 2056371) (lf 138004682096744) (lf 2056371) (lf 2056371))) (node (node (lf 1302663) (lf 1116998269764829248) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 8043735279319965663286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 137998775877654) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 7231889363602151653384) (lf 3350935) (lf 3350935))) (node (node (lf 14563844233) (lf 123154362876000) (lf 14563844233) (lf 14563844233)) (node (lf 55530505183301) (lf 105561572851776) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321423) (lf 134705073340448) (lf 15101321423) (lf 15101321423)) (node (lf 3244337) (lf 891789699013197836) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 954873077803057192) (lf 1351717) (lf 1351717)) (node (lf 110514207752328) (lf 8486511196778003169364) (lf 110514207752328) (lf 110514207752328)) (node (lf 135805189808295) (lf 1130514568956166192) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 828753601907441700) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 1008900883859898412) (lf 104465953521726) (lf 581639)) (node (lf 4228259887) (lf 8486457131592242069548) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076869) (lf 1103463281961631756) (lf 51133264076869) (lf 51133264076869)) (node (lf 2040055) (lf 7231799291609604079624) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 109960223342664) (lf 11879456909) (lf 11879456909)) (node (lf 4362592311) (lf 1026920777712959542) (lf 4362592311) (lf 4362592311)) (node (lf 52233044189211) (lf 1130514567211335702) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326221) (lf 999900281473581064) (lf 3326221) (lf 3326221))) (node (node (lf 981871590588432522) (lf 1117019159478976523) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 981894678385999944) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 1103490771363348516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 828753600967917590) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 981901273039798312) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1008926171754922074) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500509225) (lf 16443179112) (lf 66527500509225) (lf 66527500509225)) (node (lf 3482023) (lf 7305766427282834440228) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 891813892429758502) (lf 286739)) (node (lf 26940786663433) (lf 125352782102568) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 1035953267077333092) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 1103512763743715396) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1269899) (lf 1026920779659116598) (lf 7969885260326791331908) (lf 1269899)) (node (lf 12953460881) (lf 1035922480751755308) (lf 12953460881) (lf 12953460881)) (node (lf 16577716441) (lf 1103503963892465676) (lf 16577716441) (lf 16577716441)) (node (lf 2056381) (lf 101164196823048) (lf 2056381) (lf 2056381))) (node (node (lf 1220755) (lf 112158642372619) (lf 1220755) (lf 1220755)) (node (lf 175926223028272) (lf 918839884214009920) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810525) (lf 1130507970409906202) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 909801896888844296) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1008900880973791272) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 9150539935839179931724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1103490771497566246) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 7305658335394219212826) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 105562444922920) (lf 909818391173873702) (lf 1335443)) (node (lf 11476942986) (lf 7527136367765052981292) (lf 11476942986) (lf 11476942986)) (node (lf 16040845519) (lf 134699301470216) (lf 16040845519) (lf 16040845519)) (node (lf 203417570787410) (lf 134705073340496) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 647185) (lf 954868679756480523) (lf 972888577166475338) (lf 647185)) (node (lf 105015777091751) (lf 8412616117599299239990) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568218308758) (lf 1103486372243030036) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249018049) (lf 6494001586253917896712) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302679) (lf 1026940571136852058) (lf 1302679) (lf 1302679)) (node (lf 5033730115) (lf 8412724209487914467392) (lf 5033730115) (lf 5033730115)) (node (lf 1810637) (lf 138000520839200) (lf 1810637) (lf 1810637)) (node (lf 3162411) (lf 738667310071709708) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 100064014286888) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 1035940071595622476) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616135) (lf 1130512369530224682) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391835) (lf 999889283538255904) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 136348502523944) (lf 855785096081817648) (lf 11074084997)) (node (lf 95119232770189) (lf 900814491930394668) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1130512367248523272) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 828739306377019400) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187857) (lf 105561572507659) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 954863183674900534) (lf 16711688377) (lf 16711688377)) (node (lf 1777865) (lf 1130494776001740822) (lf 1777865) (lf 1777865)) (node (lf 3383707) (lf 8191120055436793167880) (lf 3383707) (lf 3383707))) (node (node (lf 118757323341960) (lf 123154363039840) (lf 118757323341960) (lf 118757323341960)) (node (lf 97926090784102505085681668) (lf 918844282260521032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1008928926708908190) (lf 138004682096672) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424565) (lf 693635713455046676) (lf 3424565) (lf 3424565))) (node (node (lf 55528357437477) (lf 1035937872303685672) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 8486529211176512684116) (lf 1663051) (lf 1663051)) (node (lf 1108012517094375590) (lf 134702926594110) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539301) (lf 8191102056431446442020) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 1035922481624170540) (lf 108863999836230) (lf 1630343)) (node (lf 7449468971) (lf 8265123224305089069100) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429731908) (lf 134699569905676) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023607) (lf 7969669054559328321544) (lf 2023607) (lf 2023607))) (node (node (lf 1543675923) (lf 1117002666804314123) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956087) (lf 1035927978309894198) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909840411) (lf 1130525562327777302) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 7453340364479616499720) (lf 3260687) (lf 3260687))) (node (node (lf 12684796045) (lf 126453166358630) (lf 12684796045) (lf 12684796045)) (node (lf 8412670170696942895236) (lf 9150593976835685220424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564942040) (lf 134701180911652) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408193) (lf 855785094336987158) (lf 3408193) (lf 3408193))) (node (node (lf 56628003266595) (lf 116555346772008) (lf 56628003266595) (lf 56628003266595)) (node (lf 1679437) (lf 1035947768177016922) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 1130514569895690302) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506547) (lf 999889283538616356) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 999900283486847014) (lf 1106053)) (node (lf 57727649128485) (lf 136347495776296) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 1117019159479009382) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 1130522267014070342) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9887652990688889487364) (lf 100062672109575) (lf 972885277557784644) (lf 9887652990688889487364)) (node (lf 100067571941522) (lf 7379562420672666271798) (lf 100067571941522) (lf 100067571941522)) (node (lf 16577667223) (lf 1103464382010146836) (lf 16577667223) (lf 16577667223)) (node (lf 2007261) (lf 6125057697579801018376) (lf 2007261) (lf 2007261))) (node (node (lf 1745045) (lf 1008922874092453972) (lf 1745045) (lf 1745045)) (node (lf 106115691421873) (lf 8265096213702441074752) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510321749) (lf 137999044706330) (lf 6510321749) (lf 6510321749)) (node (lf 3211553) (lf 74773770665992) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 1116987273641295912) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 981896876067078220) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139018789) (lf 1103500667102363686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277139) (lf 855785094605422618) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 116557292929064) (lf 999890383721447462) (lf 872488965)) (node (lf 59926672416811) (lf 8412580083304722071596) (lf 59926672416811) (lf 59926672416811)) (node (lf 101553310987325458780586000) (lf 1103473177297993736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 138004682096720) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 1008911876090232843) (lf 999917871512141912) (lf 647215)) (node (lf 105015642841255) (lf 7822338321638029361206) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 134700107169812) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 7453232278088559411208) (lf 3162371) (lf 3162371))) (node (node (lf 12282224791) (lf 1117012562409111563) (lf 12282224791) (lf 12282224791)) (node (lf 13624713411) (lf 1008911878103760960) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451407) (lf 138001460477984) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326251) (lf 7305703363693911605260) (lf 3326251) (lf 3326251))) (node (node (lf 11476967587) (lf 981890277923356712) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 112158642618444) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 1130522265135022122) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162463) (lf 91266444738592) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221601413) (lf 9329164328) (lf 891809490222497840) (lf 13221601413)) (node (lf 103915460010125) (lf 8412634126500250615852) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 1103500665089097736) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 630578721601978376) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 981894678989979720) (lf 5435957261) (lf 5435957261)) (node (lf 21072691226) (lf 981884781439172662) (lf 21072691226) (lf 21072691226)) (node (lf 15101272277) (lf 134702523662358) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 8191147077034557440008) (lf 3260681) (lf 3260681))) (node (node (lf 118759605043336) (lf 1117018060974129252) (lf 118759605043336) (lf 118759605043336)) (node (lf 117111747322053) (lf 8265096218100487585864) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690051105) (lf 1130496975964553252) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359031) (lf 891794097059708948) (lf 3359031) (lf 3359031))) (node (node (lf 125905692565667) (lf 954875276826345512) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 9150621005030519259220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498697) (lf 138001998348358) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359083) (lf 828755800930730020) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605864921497911300) (lf 94566456066059) (lf 972888582535184458) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 9150566939844758159404) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429617172) (lf 1103473177566429196) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 206716307161176) (lf 6125012661583527231496) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 954875280248963148) (lf 10134659219) (lf 10134659219)) (node (lf 8523341855) (lf 7822320312737077985344) (lf 8523341855) (lf 8523341855)) (node (lf 12765570287955624935450) (lf 134700509429786) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195157) (lf 855758702970912776) (lf 3195157) (lf 3195157))) (node (node (lf 120958896783508) (lf 9060728938) (lf 120958896783508) (lf 120958896783508)) (node (lf 56629748359235) (lf 9150611991234194735176) (lf 56629748359235) (lf 56629748359235)) (node (lf 140752589668568) (lf 1130525563267301412) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227973) (lf 7453340372176197894166) (lf 3227973) (lf 3227973))) (node (node (lf 88859811120682653817520134) (lf 1026940568519524392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 119855224012890) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355938164705535475754) (lf 1130525565012131902) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408249) (lf 999889284209819684) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 7453340380972290916390) (lf 1597573)) (node (lf 10920940892388331929636) (lf 7379517379178834346028) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 1103458883646619656) (lf 6375989319) (lf 6375989319)) (node (lf 2097390) (lf 1130534361642156102) (lf 2097390) (lf 2097390))) (node (node (lf 11611021453) (lf 1116992772206690358) (lf 8781560015069509140550) (lf 11611021453)) (node (lf 20669825044) (lf 8265006136212335362102) (lf 20669825044) (lf 20669825044)) (node (lf 16577716423) (lf 137998641659924) (lf 16577716423) (lf 16577716423)) (node (lf 69826975096895) (lf 7010501413119470108680) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10256632915856606773254) (lf 116557561544788) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 869299194305118384) (lf 9150539929242110165056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832853205) (lf 137999044902938) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 999873891047030792) (lf 3178789) (lf 3178789))) (node (node (lf 14966841503) (lf 918834384642424872) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 8486511192379956658252) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134568226422339960868) (lf 137999850209318) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3473749) (lf 8191210137324945391642) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 125353386082344) (lf 891813892698193962) (lf 1409392645)) (node (lf 26941055082509) (lf 864785694911365164) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632368042000) (lf 1130500272620437512) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023635) (lf 134705073422430) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 1035933476740448320) (lf 1302673) (lf 1302673)) (node (lf 7010591510958326464662) (lf 8486421108292781178934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 137998642249748) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 747672311913824264) (lf 3252619) (lf 3252619))) (node (node (lf 12416376969) (lf 1026943869403299936) (lf 12416376969) (lf 12416376969)) (node (lf 14161633475) (lf 1026926276613275712) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357382577569822) (lf 16442327072) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3457325) (lf 101164465848332) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 105560230330408) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 981901274113589332) (lf 119310502125705) (lf 119310502125705)) (node (lf 127008828350631) (lf 1130534359763107882) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 108858631045152) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 900814492802809900) (lf 909831590682116158) (lf 1105927)) (node (lf 846771849111306380) (lf 918828890439909420) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972369429) (lf 134699302060040) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 5682272789415183171592) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 1026930675263766600) (lf 3288604689) (lf 3288604689)) (node (lf 12953559213) (lf 8486511180285328752694) (lf 12953559213) (lf 12953559213)) (node (lf 16711950553) (lf 1103489670912180246) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 891813890416492552) (lf 3195149) (lf 3195149))) (node (node (lf 10404368998033136959498) (lf 125353654730852) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125907571875973) (lf 954873080621727816) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332555800657) (lf 1103486373316771876) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359035) (lf 7010456384819777716246) (lf 3359035) (lf 3359035))) (node (node (lf 1026915284114751620) (lf 1035940071326973992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813212455107) (lf 1117009264277127252) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273269289) (lf 16845832272) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539307) (lf 7305703376888051138596) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13490069641) (lf 900819990092513334) (lf 118759604682840) (lf 13490069641)) (node (lf 35737416572945) (lf 1008900881645305900) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330671253) (lf 1130507969470382092) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445854497302812229816) (lf 7231817306008113594376) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403111059) (lf 1008918476045942860) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372703) (lf 900825485704495168) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066955) (lf 1103473178505953306) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 882780299124572168) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 136347898544139) (lf 1302559) (lf 1302559)) (node (lf 12027736546106405347334) (lf 1117002666804592712) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7181475939) (lf 1130534359360454692) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 891795196571336726) (lf 3227975) (lf 3227975))) (node (node (lf 100066766635142) (lf 1026943867054456872) (lf 100066766635142) (lf 100066766635142)) (node (lf 100344827939109294114897932) (lf 9150612004428334268512) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742821) (lf 1103490773510832196) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 7453250308979743342630) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p38338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49be1178da8a4db0c2c933526b95260bac51d526995260bcc5145267a4ce0b9c1798b46a4cf2bcc1758aa48edb0c3c3b6875ea4cb37bc20e8dfca4c7023c1155261832e0c228bec19522f9497e01b803918fe05a4658525d85e60b5a40ac817102a451292dc2d70ebe205c3fa8674a4b334142f88d14a1bf437c6165257885e153a92ac333002948be20f841b245d494e2e284aea4a3066c1588308a49f03e48cd524d836a076a925c2cf059a0c0a924c277248f1a2c313524586120b2418252439a7a060c6735241a436330c0c08cc6a47f05fc6968181030634148be8cd2a47b200433a46bf8d0a36c48878dae8d73019413480b90dda1afc39286e90d721d0c91e51cb812208ac1178231035a472a91ed17f05420c0c1858286a4771c6491cc7f30da948de3428c51221e313a90cc065041e486291ac2a123bd48ce0318120a4631a1420e8421245f364c8878d90a3bf018c8ef522781da03d4913522d81c602e2915c299225a0b5a914c8170ebd489e8cd8d00a44b032c18452238d0a443c70a522181be036c618521f853248768a18674a437060c0c48cf8a3cb1cc48f28282a43300e403952178e9a0a6290acd930b6a3842909c8050dbd45e68bc8282a4231a146808d150b6a443c68950d18c5e1a2486887e8a41f1b3c353520d8d9e4512905ce15094238c2904c06523e9481e0c0920581720264901c6e910061b72363c78501721b1c37946c38e461ca435c86c30da21e0c8ee52018dda02e28ffc0b90dd21bb435c86bf0da21dfc8eed1dd00ed47f605c837b0dda47ee3f9877ea3f301940338d90a3ef06b411751f5836607d28f9c5b523e30ccc1c051ef8b6a0dea8f6c02f045d45f6047917ca3d7443c70c51e99a26443c68a51e780e6000c08f51e5900a1d128f0d1e10171478e3f98700a3c31c043f986eca3bf02e437686bf0e02049a8eec00706f5476e04380891a09476640186fca347018c8d151d780c600ec06c917780e602e48bb86d0a3ab01b415781fe8e1f1f8438751658d1e1a2c05f9164a3a71a2c3124d659aca30d41cc8d68a3a306f411751cf861606928e6c319055e0c0a8e5c26500ca02e48bd86ed06161afc1818725054207ca8c8d1910e4547260c4811ea38f1ae437e8120a38b200c39151c3832e05e28d9c4ef23654706402870aa37f1a3c8dec25d04c246ee04881b7045d46e6401877aa36f104c033818d236b02e437686bf0efe0de28d9c15f01721c2c40286eaa3631ae48d7c715034d467e07a8063233d46b618280cd0616103c8d5c1a5017246a68bb8714a34f191c31d806b00da0b0c8b851a5817e0a428d1c0f5234302e48cfc6ed233b1afc3808120a337065c8ab51998e06465e3f08726a32b047c03991938dfa464640186d0a31f1c5c37bc8050ded46361578308a317024411550f3812643ca8c4c6c30e51461e88784aea30b20643ecc80b0fb1460e39480b90d861bc28bec68522f907760ee801d03c94606047917ca2ff06cc0f9517d81fe059a8bdc28122f302e43a1917790061ba28bac685083e106c8b9ce1f221e38aa8b8c0c7061145be8b38d7ea2db132c254516b828a05da8b4c0bf0611459e0da81fea2cb0ca418251638cb21a948b0d0c10ce5457e00f915d8066076a8adc65f22b31a94367c8150d9e201e4038688a2af1a148aac08f02cd431632c90c4a2a71a2c30f51518c36453e06583048ebb19bc164813105260b021abc65506ae14ac24046cd8d9a1d72364c2d70ebe1d8436786c90e961fd43ac82990cea0834153512da25a1d7a8a6c655098619fa0dfc1bf0382193a88dc2e10a5e446a8a5c13105854526050840ca28f0d0c20651458cb21a9a893d1270ebd450e3fb914190161d32365c7f90d961dc4187513f8ca21aac33d513d8ca20b34355867ea27706ec01a476d8d9e1db289cc6610d4d44de367876d06211d5e40b87568f7f159c3cd880b0f7d44d608b8176a267195422584c50a5a045c24151318e9e0c443658770a25f2054896c8170e9544ae14d90f78d1243dc3a751298d5e44923f6c7ed0c5d1e763fd879c8f5b205c3d65127902e1fd2892c6510cf5448e365875b055144863fd874ea23f0c9488ec28f0199163601780310b19446e0508178a1af190c31a90d6a2330b8434e51178ace1f063fc87fb0f81445632985a2a227198417782a6a223006c018836a845302440db8228895b0cf4256510f8126109419e83eca21b4434789839d1e1144368828f1707423c1a885c28322131c8c4018742a20f199c340510587660e6c786510380de19ac1c75101824243fe3c090fd8fc21c0a87dc0c5019200d287cc6890f9243de3fd880c837706e40dd864ea1eb024c62e90f3884e0fb2878c6670cf543be30f90ed885e0332875c527081143a631e86490951439e208843a8f6f200c3db50e58a4e1032341c6510d05438e03480e901014386401878c895b024c21283e4894f12b431f84a6a1bf31442778c5ca1bb1a24187880910161dba86dc52f05c61a7286cc6450c6e435e17090d58a5e1a72869c51507a2180427986890f5a434640b8806a19f1fdc3e3c80b0f8d433628a86090486432e344873f0fce203a864c5270d39431e28a83d109f1431633a90c38d4a43063fa90bf902e205285ec6490c7e07fc2e750bb8bce12e433c44518cba19da227c44f08a200d285cc2e705a9) (ReplayFast.packedGroup 6 0x30743b6917d0c8e18ec92282c703ce25dc3428bf7011e18cc321830d24fa0a643aa87510eea1f9c3d1872d043e179c2ee85e31702306460981fd0b4a168c1a1805d06ba0d445ee80350886144c07c927708dd49f627d86330c8649f293bc4b1029d1db691582d7042a1db2929d17d0c8e18ec0a6924f0581486e929861aa3a706440c791d3228945b640c8c9b90161d8244cc06101b2060c0d2811f05ef478c38c42a5a48e0a9464d81a90d1a1a14323863b0d16191417b8069009a03a40408145028e04e4160889905fe45b468e84ab070a49fa8b6c63b0c8a49da17bc2f71859346e3ca89758ed61b9a364c6d110061bf409242f785ee0a9464d81491a150bde68d82f70d91226631d8645060a066c0cf84a88d931b2468f4897806e00ec636873599fa1cbe073825305211b2603082a5193606a415084fb0432084c6858cfd1a0201640da82b3055e076c6618d0f0462094c124921b19f231b468291db01b200dc13680750da2200c37e872f023e003c11342f78772347a152c68f0d1a04240bb41e5a4e61dc20d4c68f0d1a0a940bb868b0d1e1b2493382e50e6a0c9419182a5113213ec0f2916d0332455c01781ff0352329c57982cf24f22bc414d8ca30eaa08343ba8801250106a68b6819922ae03b434284fb0d920a9439a897503ca225c8be868f24da499c34582e50646061431d8645023e1bf4401871505ee06940d480e10aa2153c21584ab029631528b6c4fb0d920a9439a897503ca45f434792670d160b94191863b0c8a4a3c65d82f7252235160a584a892eb0794579868515ae45f44ba8d4503324a1c6774d458d161a3c93382e524f20c924bad17d0d161a3c93382e5064a332c0e6828b145107968be868b0d1e499c172832511320bcc4ba81e5199e459c6a28cca83cb45f44ba9295033233bc05f82f30d1e1a340be929322fa023c345868f24ce0b9419283230c66190c02a825301560b3c8b681e50b460d6467985e717014a568be89750d161a3c93382e5064a22648ab802f03fe333c93c929399960834679497585e61a2c347926705ca0c9444c82a312ea455c01781ff24f235146a952898cea49a634487f7101620224bac19922fa0a8c17989750d1e49b4933868b05ca0c8c0c29269194e4a24077814b1872036493dc1a5233b467438c526985460bcc345868f24ce0b94192827706462264319864322ce4a4c93481cd1aee0a643a882cf22da1f9c396821f0bc649ea949c28b24cd4a363f3872c8e6b1b2444c926705ca13ec347868b0e6a0bcc1928cf922fa331c1518d2922ce34946a2c1cd05162a4a39ac2a50d92499c172868f0d160c8c67c8c9f22fa331c17b87351861226e025817c8e6b1a34319868b0c8a0b3c0a58af10906351456784b50af22b8217bc0ef0d1e1b24933868b05ca0c8c57982f705ea226c44b82a509f601c408f82cf029e1c0c57884b10fc2196433b87350fee202c3a6876105320b6c0e481cd044d0a9636482a522fa03e48ab819925194a4662e928f8d0a2bcc56b92878a664a1c570528d8d1e499c34582e5064618ec322814909514a2631d923d8c8a12a2152c6c905ca499c9458c2d2512330c08488991a160b3c152489992ee0bcc44c42a589f60a945798af105361d543ba8801250208641098cfd22ce3402152c6c909f60bcc15282a3183a340414d91670eaa33f43ba821924794a2e347868b028a0c8a944c68f0d1604ec19152878d1a1a2c2ba5285871212ba3d7c68f0d1a02fc3d78290a5070c6418146c98d9213ec319864305ae1d7c40b874b0532071c0e885a515cd4a0632c86748d931b240e3922aa4ff15e42a75279811e1a140b3868f0d1a00bc00d80f903b61ebe129817c8eb7202c3d746c9a4fe198427d86c905ae1d7c3b18767102e1fec3ba874b0eb6207c14c82a903a2047493c916d0d4d49e689c86330c86169429886850c7619145f4853324f22ff2364c6610d9213ea93fc4fb05ae1d7c40b874b0c66190c14c927d838e074493dc5a5182545b660e868517ea18ec32285310a6645b46035279899212a293bc53109511cce113811f23c61cca93ac277226f182c31047c1a26e1d7a2b4c5690f8219da939c7fb0ff1492e687917d19b913ee50c868f0d1613ec17282eb05e626fc4d5884985920c8a27dc84909f6492c67c9245832e4912925c4fb14321a3434588492496285c32c82d70ebe1d9c40b87750fea207c33b91450962156c29885731405496e8be8d0a8f37202c3cd48499092474e40c880b0ec20b5a424c68513f22864346868b1092285c8a285310a66280c425c4cb0ae52126319863b0d16134433f44fb8d1e1a2c27d8277109226fc19182cf142e0b5c50c86430c761d8c3b387fb0eea1d6c40f82c91356198415381e724b61a942d8860b0b962842424c76d05ad13ee69b8d0f22fa33740c1868513f22864425868f0d160c946e089bf01be13ec118827924c636a411a8c7f02d232c407782d70ece1dd440f92730c16474a27dcdc101be343c8be8cdd03061a144fc8a1910961a3c4ca88491b5209741318169196203bc16b876709f61dd440f92738d4a1aa4330853723bd2126687917d14322134323863b04420b643b38775103e13ec352866123a20b1c4d544fb8ece1dd440f87b50d0a27e450c884908461074353862b09f52126134884b109245e2938c3ed1bdd)) (q (ReplayFast.packedGroup 6 0x7240cb817f01161f8c2f88da91a5a09d48b78d5723ae477610c8dbca2df031c8b347e38542031c03087e323ba47dc2d591f122de17148b38d68a2df0a84063916ea3ef032c06382070c3606d46bf51dd81164a4c0fc819702fe032c8fb861b01164a4c03085ab23e217146f68d3b23ba36ba8fbcdfd1a9e36fc8eec26d23ad1f8e063806103fe08140da85ab23e21f8c6bf82191c8d1f8e2e28d690432387230bc39906f507e68be819919de4ac40cb8cdd0162333c9498cd304da331c06c817f00c2022405c86f10f7a1f8c37687f30efe1ba440186d102b2072406580c701861a140fc91dd19ea17c467383ed0066185c2d58200a3bb032c030861b0b8a16ac6718cf3074a47720fcd17d033233bc958819719ba02c4667929319a609b466380d902fe018404480b90de21ef43f186e910061e3406381f9199606d410085ab0c2e33d42e28cf319c633a41d287af8aba10f230bc6a10c2d07e68be81f88d9302a412f41f9843233ca058c159039206640cb917d02fe018405881f9198e337467780d904e24ac436492b50f5e02e463586e90dda00dc40187f30dba1c9443e820b19964a346698223012d21f6061917f03e647dc66946c9a2fa065c0fc8cdd04e2331c06c80b10c8e18ec0f382c700c21a3c345832519aa083c186887d257107e603881f90d9203649108d2e8d9307e40588159039206640bf80cb00c21b24107820b255a3562364c0b102fe1b241388c9ea3cf030c8bf81f3232b47dc6964c9f80c21b643de872903e6003c002919483f302c40cc817f0186018495f86c904e2327c0fc86d90f7a1ca48bf81f30e0b47dc6dc46d980c21b6438291e6993f4afc3648271016205fc03080d901a231c40b492a1193e34b4077917f2583466408f41f9a57e1b2413880b102fe032c03092c10fc21bbc39381f303f2002c2d580b90c364b2e2119174a58302c496246c98162065c0bf806124be34dc06c86c900e54afe1058213257e02c40ac81c9033205fc065806125824ab695687e125894b2634282eb15b54b1e69e910f1a754b16381817f2587018409252c19af64a346de52bf81b2353295ec17f0349326695687e10e360692058c19719320a8c05892bb842637ea8d4c0b9235206aa64cc19722fa0184347868b198e337406c827119320c948e7820f061a4ae417988cea57345f4663819719ba0c340cc8cef256205fc95bc0b90dd2200c3a18286993345f40cc8cef2562065c66e8271198e03640bf80cb0186018434292b501721ba440186dd0f5e31ac01b809907de0fa467383f519d11ebe8be819919de4ac40cb8cdd04e2331c06c817f00c24ad405c86e910061c543688169193200e4039820b0f5d4ad6044808519a64a8463552b18d0a106c20f8ce7221e338a058c19700c20a8c92f8d3701b201cc36886d31006201437486fd0dbe4ac4058826504d637046d49263254208c404b8c7ea563065c0bf806125624ace65880ef02414ac60cb8d3701b206646fb817f00c205a463f808501724abe20d8415083e488c6f751cf9b820a8c66a47afa2fa05fc6658cc7239e1eba956c26b036602243778727017207ec2d5860f0c3645d472152aba3c61c326accd592376368a954c2b125054a360db928ca54f0fb46e347778fe61dda952c1dd03c206dc12e52a38ed61e12950c08d049a08aa901d20301714a7e02a824f253b06dc0ed529b8dd602e2870c0b9087a4384374529981b234a294bc0f101de34048be8ccea52b368c1698dc0a52702448e8431583ca0c52948c0e705214a3604882490459491691d81a4a3ab0abc19247f9851609723b6c1b523a91d3e07a88988e9b0184068809700ea1cce91c86e08e5b03d408f44fb80da459a10fc19706090726323863b09f606a4152917d03921d3c396874d2522087c163819724f249141098d82843f13ec0d481c90e9e0a9439687f90e9a01c492982c925221db40f086330c86168c32c917d011e079c036821f0bce4a1c33b84b1029e03e401a83510e662bfa10fd281043e4a343fe524583921d3c947874ca3a718648a9472d83920a948be8ccb23a61d3c04781a9054213ec03080710d1e191c31d874d24a6349432c80d90306491416381e723a2097c12c816904ee053c65184b1007203bc33b811f0ffa1bf43f388030e5a1b4410f85e700e9474e3a781c9054a06a427d807123a61d3492982c924fe3564948c21b251f4a04943c7f7242f202c90b527f8d1e1a3414880bf01ce49f68ab80f902f9474e15281a90eda076c3fcd17d0c8e18ec01781b523360b1a3b6c68f0d1a1d8602c805502f91d7e30c861e839307243a6c74f03520a940389253059a0b2427d8b450e670bac3b641c989f608640d482a500e2494c3a792810ff21fec3b887f710161d843a681cd03920854164806105361ccc06c875f18330bac18749778c8618cc2d2475f91860b6c16b826d044e061439888050e2e0692399c2a522fa06a41508cc7062a03bc46182db05ae474c13687328e9f06a4152807124a60b34164917d09f62d1c60e89770e9e0a6c14c8109042a08640a7831509621dcc33c877510011d3e4bb84fb03520a94038925305922d1c1668c1d0eda45f434787550e961d3c3ba88170ff620043af877105b60c541108277043609f433c926b096209740b4814e92ef13ec0d482a500e2494c1648b47059a) (q (ReplayFast.packedGroup 6 0x1a3434283030542049c69e84ef0e4e09941358d2f1a5a4a846388d4108120fd44ec472780c203d40bf92c123cd049e0bf80cb01861a141f68033045e049c696870304d6465c8bf470d83f207a435ec0b10d7a33e236ac2eb135d1af6151827101ea05fc03081270e061f8439391e70503084c6a641f983d234a20fbc2e7259107ae3428a9d05e62cb20f4c1f9050207a492381eb05424a0c6c341eb83f20a040f49227113107a60cf80d9016205fc06580c300c21a140fb870d19321c6438d87f30fc21af436a87010dde327c039820f03d607a46838dcb010e03d405c801508360cac9534c9f82fe018400181209933036495e474f81ea0482386c1f70542067c06c80b102fe01849418d0b1bca03d43868d5d1aca0bc2386c0b11a16021c06c817f00c24a346d3919f04d602e420a841b083e488c6ed41f7833e0364058817f0196018436f874f039207dc6838cfd251a326468242f180c2082c01d8072850307e4058828105e21d3c68742f182fe0a0417881f901b209c464f82130e9e02c468f42f1850202c40fc874f1a010a060fc870d1b12380463c80b11a0207e406c817f0186069438d82f105a61f846c08749045e08ac95081b70462360c6a98215050138060588d01010e07e406c817f0186069438d82d30fc236043718735845608c436c470d816203640bf80610546343c07a927a83f30c2c0fc87350e1936360588d0f01ea03640bf806100ea35968e386d0994f030c0d681b324dd1cd605882a106060a8c68780f501b205fc0308735233a069a39ac0b105420c0c1518d0f01ea04740d0817f00c2048437e88030da21cd46538df5091a37b41cf8df0994f15946f847358d1e1a34058817905420c0c1518d0f023a068429880d900c201d403d803b041e1cd48e7470d861607e4150830305ce362236cc037012d07de06c80b102fe032c030820b035e327c36c82730f7a348439481f68dbf03641078265193d07de0fb82e98b56186a103cdbf251a35fa0fcc30b01621a3c346817903f20ba4043868f0d1a02c40bc806102fe0ba439686fd10061b4438187e10e4e1b7c105820f0e021fcc38680f5040e057c27787351ab2372c110819f25291cd6950872f1aee355c0cf82d31ac11b7e06c817f0196018464f807304ca09ac1398005007635640fb92a10b56186c6df42e981b202c40bf82e9193e09941358d0725423412174c0b1041e082c176420782fe018410387e10e060492103c0d90dae0ba410342ed8e6a341a174c7270dde1a3c34680b102f203640bf80cb01860184342803d05d2443c1f4840101523804702822b082636b413580b885d300ec0028d6d05da083c17442ed819601840fb85ab0c36454a103c68f0d1a02c40bc817700c201c40398075041e082c1038d6d05d31cbc6e3420780a6032c0618685221e0fa41f684011aca02a48ae41f98d1e1a34058817901b204740bf80cb018601843428d01010e03d439686fd0e061c0440187e10fe61b44377870d02be07e46c9910f07d210046c88d951b1a0e7c01e807483f3021c0bf86470c7613bc6cd819f058e362493682e907a602e2058c17f0196030c3428197033202c40fc820705da4a646c48d9b1a524ae49668d8124c608bc118803307da364c04586df061a360c96292a10fc231e437180968dbf4ae494c81a511321c6c94b87e1194e1b8c0b4837d812e31e2176c19922fa032c94982ed0dbe47741be46df8d0a18ec32280890116461c6d8437da52606640cb917d02fe018436f8da91a5a0364705837d0171382e94980cb0c76191413a921b1b7d32ee13682631b811b7e0cc819722fa05fc06580610c76191495a837d017209b4137921b1bf90df610381f902fe018437687f30e020492176d293040e07e40cc819702fe02fc0308df71a9236e406c808904da0bb405c86e90dda200c3f986dd0e2a1c0495e811f06160c3400180ef1b9632ec14881690462025c64842ed83321a148bd8e25221e38642098e30840f07e40588199032e05fc06580c70186018434282a105da366c6fb8d49252603646dc808904da45bc6bb803b0dbe475c03986d110061dec8bd8e25221e0fb470c803306560cdc1038e0b0b560e641be517b8196106420e8e191c861f8e2e2861a8dbf0bb40cc82a10162366c8b78d7704323902176c0b1032e05fc06580c300c21a143f192991b1234a491792b9259a3604931822f046200cc0db83ed1aa6364c04582ed100a1b7c04b8c792542360c1868267042a45ea176c6eb0e2e02e417681a4a59b02c495c922f032e362494c817f00c2022413680b90dd2200c3688d9f00ea0edc6ca52b9806e00e463c8169194d48be342922e8fc7032c3f191dd8846105420f91751a4b186c2e28e148fc7065c03087e30ef6200c3688d250076477469b80d900e608646fd51dd9a4a00ec3f1877b10061b449498061257234b406c91dd00e54afe13a8dbea5731f8c3bf87f30dda05fc030808904da02e495ac0d9255b03746a04d258fc61dfc3f986ed0542065c0bf806122de4ab46b08d25011209b406c80b8a3ef0c3414347e38542031c3f191f722ce032c061806100e21a146b6910f07da35a419583371aca0de2956d29322de355a8fbc7e325260a840fc819702fe032c06380c30d0a07fc01983ed1a7a37bc6d8808904da475c10c8e288fc74a4c15081f902b2) (ReplayFast.packedGroup 6 0x4ab4140841b083e4b1a388c0c3035a06cc3884723810e049c37880cb050e186c2d5817f0186018434286430c7603642e78375221e1c8c0d6800f036608bc35f841b23651c8e14084150e3f106c7104127824e02c4107820b0426347c6e68d7b251a07e61698dbc824f1bc406582870c3616ac0fc819b03d2049c0bf8061249634dc6538df7010e036495792bb05011bc60fc819b01621a3c34686f104e209941358da90d723702378c1f9033602c4347868d1b1209b41338d811b061ae69508178850f07e40cd82870c1f183c13982751b11183e6d082711bf90a1e95a81f9033607a4058817f018601841438da11a4237f47219175010e02e437488030da21c7c3078dbf045e08ac0d681b7046235fc105803b050201dc0ea85d71c8d183e05882d31a410a1e95a81f9033607a405882871b3637dc68e860f0e4d185e8f58e248c1f02c468e808702fe032c06380c300c21a141178033035a06dc1f68d771c4a082c01d841d050202e42d585b50dd238644018722850f4ad40fc819b02fe018434786850d16108c30b8325050e1bc404380b90dda1fcc3bf860f0d7234a46c48d931b061a8439446b98e8e1ae4107820b1ab11d1e345868f03360c940618685035a06bc653822f1ab21a846968db10e530c342778b2c8d73108c0bf8061010e02e437687f30e4a1ba440187430d161a3c0cd832503e60a843a386a10e521ae469e84ef03ed1d1e0618da91b8208ac11882828e531a8435c830d0e5207da35cc08708461a1459686b90e5313bc6e346f18d161a3c0fc819b064a108c058817f1a02343c67c8d070d42083c18688cf0d710a1e0fc819b0c2e108c058817f01120a1c6808d0f19f2341c107830d0d71185e21192b5016205fc06580c300c21a1437881c91a021ca48ed8d0524b202e42f8910f07da1bb49088d1306560cdc3f98d110efe185a394c0b102fe032c06380c300c208bc950928d006606b46368cfd010a00dc10580b905021ba42d585b51006344c391c6d119311bc621192b502fe018404380b90dda1fcc3bf82870c1e1bbc3f087bb0dd2200c36e81f90336030c39186a10de213bc6d8822b254208c436c8c868e47021c0618da904564a8411886d918fd1bc60bf853e8c1f032c06180610d0a0f3c1f6803306560cdc1178dad1b02183c35f4287a56a0a1a307c5b50c2d0a1e06180cb0d0a07e40cd842302fe018404380b90dd620143858787050e0fb4195910f0dda1fcc3bf860f1a52350469d839f23dd183e0fc80c30d0a032c0cd842302fe018404380b90dd620143858787050e0fa41f7910f0dd2200c3c682d30c1d1b962da8d948c1f37c46f6855d073e10da143c087084605fc1698def09de17c437241f9824e02c466181e919de030c065868503f2334c117803307da339c2778ccf036e332c105868d0d16331c67485750aba27d2140d18303e907e609381e919de4ac466782870162330c043817f01960184135860f19ea186c2d581f903ea1ca43de86f10501183e0938ccf04d607a467792b10162330c043817f00c2183c67384ef0be2331c06c80b90dd6201438587870dcb0f7435ec01102bd183e0588cc3010e05fc06580c300c21a1488783ed19c60cac19b85b519c20e641bd877f0fe61bb4140c0b901b2331a0f4c127033a333c0f481f9842633ca0f4c127033a333c14380b11986021c0cf8cdd04e2331c06c86470c760b1c0bf80cb00c21a1432181e924da07dc0fc8cf50c3616ac0fa85cf19d21ca488787bd19ce1bc420880b883f30a1c0588cc3010e09c406c817f00c207e439487bd0de202e41e984170842488c67341f984e20b9c0f941e9824e067466782870162330c043819f19ba09c466380d90c8e18ec163817f0196018434281e903ea16ac140861b19aa33d42da8ce3221e339c20e80b90dd2200c36e81f885030a1c0588cc3010e331c06c8cdd02fe0184347868b04ee0c94933828119ea183c35c4287818606b40d9822f19a507a60308127033a067c66e80b11986333c66380d903d209c439188030e861af414391ce8d7b067409380b11986067c66e87290f7a1b940fcc1f905a6334a0fcc0b1033a330c0438cc701b2030c11592a104621b6463541e9810e09c40bf80cb01861a1443e87290f7a1bc405c82d319a608bc01983ed19ce1044674412783d207e435e81268e4f0b4c6dc470d9b4e4a346ae4127824e07a469b46b984e6018406d92b685030994065861b0b5607d48848286824f07a43938d490e1a07e40588cf90502049c35c826504d634bc696828b23151ae60588cf9010e05fc06580c300c234cc18c8d2f01b61ae46a7861b0b560a1c3a387f30e4a07d48fa91948e2308bc69646b99a5e108c8e586b91a591c360f480b10e1a1c9c3888cf88e4f067c69b471183f207a4140811d03d21c346a4830b03f2032c061868d0d0a191c31d8127058e1c9c388826504d6473c6d4822f254200cc63f83ed1be210246f783f509de276264cc38f072201da388cca701ea018464c81f50e521ef43c18c9f1bde13bc3884c9f8196030c342910f07da37b4195841f0701326606585ab0c3637f42d88dfa8e23021c0bf871102bd1fae40587eb0c5d1c9e65380f502fe018439392c103e51c9e06580c30d1a1a14132826b1b8236a411792a1006631fc1f68df1081237bc1fa899e824f03d40fc81e900c2)))) (q (q (ReplayFast.packedGroup 6 0x3684172860f0316021c03080b90dda1fcc3bf919f1c3e12848c18cf4a33f0ccc8cf839f1c6d467e0308378840f1ba440186d11b7e02448e88da105e2081a8cbc18b010e02c4342842f0a9e15448cf92930fc636bc8d391971b7a1dec1d288030f1a10f46d951a7a34e38448d9c4111c29469e20c84131c41360e13382711b05467e0589194a33b460c6695197885e0184143833305d20e028cac685085e153c34686430c761a2c30d85cf230f12342bc518381ea45ee15191de9aef02c46bb8304a2eb16d41c051739be245be8e68ddea2030c646eb4e4787de10e270ec03701351c46388915290fb036c20c887c9c17084c1404dfd882201841998dfc9c0301846fec39f06f535de18c8de4833701848e8822f1b3606dc138819b1aed367e06d841f0b6621f2093c127017135ee401878d0871327e88e8319234d2cb620a8061073e0dfa388c15b02ba2cb43888cef0162367c6fb8309060a0a8418588991a911c4638880930d0a10a41f4868d07da0cdc20680271af51c4638884ef165a05740588dfd1bde0c2418282a10616226469e471189de1a141698711004a008401380c9045e327a596c15d02b62cb46cf8df724a237926cfc08705a636e404891d11ab208bc6cd8e25035a06dc1388d77041600ec718806101ba104414080b90b561bac30d8805085a1aec92a8e18965b01ac38884ef165a024c342842907d21a341f68337081a01ac6bdc0b101420332596cdef24a2376a388c4ef02b6021c16987111b3e02448e8822f035a06dc5968d59812208bc019868508520fb2596c0611c2238846c98d6d085a037420a82710416186c2d582808e230b4c0ad87108e5b173c30d4711883e13bc04380b10d1a1a14143809308520fa41f6803306560cdc20687110e5a08bc6d9472d810e03741cf91b68e23099c066822f01ce368a143c0611a7a36c471080d901224744117839f1b2606dc1388d6d033702e4105803b024f1bb491c807681634ad409380b101961a14596819b1a26443c3f18d7a83371c4459680b1024e4a4c8ed817f01960184342819b033e06746ac82872202443c3968e010e162014375916f017138060af80f51c011cb60658127165a067c6ac80b12526476c0bf80611c8e1cb405c4e0185a63372143c0cb024e066c3f191008337454c0938b2d1c0202c494991db02fe032c03082871c3a1e540cd876b1ab21bce37980b89bfb33bc2778ce68e232cb409380cb0d0a382c0cf8d590e2237f4880910f0fc645be1699264a21333d420e8ce6a203067c5968127252643826fed2931b5e1f8c7234d599ab209b41378ded0fc637f26acd2931b5236bc3f18d588e2302c4093929323b605fc03080b91c161cb437687f30e02067c298817f02ba0b4c388472d8dda1fcc38086e910061c540cf8127252636a43968d2ca1c336bc1698dec9c8f1afc20e8dbe9c17382c8a98e1da48e049c05881a1239a2cb406587e31bad382e0938b2d2526367c0cd8e0585a6372a700c0cb0d0a37349658e1922f61c8a6e6c7e31c32105470a4d3b8d0a45ca143cb2d024e032c3f18e191a7638741438e149b971a146f68df7221e13bc6f74d9f8d7e13bc6dc47119afe1c426c6c6a10a7d35fe03081209af7049c94980b1039235c692c8d209acb17c41ee472d8162049c9498d0502fe01840ce8cd30e5a0b9c0d24d5984da4afa6a9c68f0d1a05e2670c2a103fd2cb68a98127252602c4596841f082638c46d98d17033e0b4c6f84b2d8196186c2d5812701624a4c8ed817f018601843428b2d19c236f471a826d073e02e466586ed08721fcc1f7877f07d20dec1998e2899c32cb4065861b0b5602c4093929300c20e94670837f23b605fc3bf87f30dda02e4683c26d1a59338603080cb02fe049c94980b123b6186c2d58b2d074a3384683877f0f021fcc3f086ed0e0602e41368d051b7206746a7c74f19a5341e030837e99c3018406180cb02fe049c94980b123b6186c2d58b2d074a332c17280c70a6206843d78db304da1ef410c8d711bbe0acc8b34ccb8d0a1e443ca87f30ed61dfc379837b01720cac199826d193f0fb46d84c99a3b6341468b826d190f15748704b2da48e049c0588b2d1a1e47346854b2d8196186c2d5817f190e37ec71a819b073e2cb46794c87990e34dc9238127239a34ca643c3a50196186c2d5817f00c2321c298819f0e2203d464c910106f532660038d8c990f491c0938c871bee47346f24c87874a032c30d85ab02fe018464c819b190e2cb607a8b2c9933032c06186851be2157421e87910fe61dfc1bd832b066649c2643d247024e02c40d091cd19b131ae91c8790965b018409090ff06fd21f610d83a50f7b01848ff47478d8e0dfa391d10f1c491c466fb819d19b91c1604a81788de31ba405c41e99976099c6d44127824e34a406c80b11a02021c378817f00c207a46cd922f01721ba4401878d1b3e3654143c55d076e10f2093c6f101960a1c30d85ab03d202c403087111a3a352404380d9024e1c14065861b0d0a190c31d85cf1c62443c2088e248e0b05fc05c86ed0fe61c94061828123ea1c12388c6f101960a1c30d85ab016205fc06180610d0a049c3888cf901b21c8c394822f006606b41f6828101163452394d1db1a0a06cc14047238d0a106c20f91e88e23049c37880cb050e186c2d5817f00c21a1404387230e22) (q (ReplayFast.packedGroup 6 0x332143c68501624654043818b00c202e437687f30efe081c37588050f0e1ba4401878d0da2153c2a88d911c3e36fc67184911c2e0ed421b83ef050e38441edc09307d10a1e1be808718f20fd46b28c83254236ba103c061073e25d20fcc18b0336021c030842b085e109c30780b90dda1fcc3bf81f91b22479c6c941f9810e062c03080b90dd620143c386e910061b74213842b018a0df40fc839f1a9e38448ee83db07ae17c4003921483f3021c0c5806101721bac40287870dd2200c368842f0856109c1be81f91c22477463c83d683f30b4c043818b00c202e437687f30efe081c8cb85b5251a1ef46fe820b1ad9066e0438287033614ec0fc8df71b1237b40c6806f22a602c430d922f0b5637ec6d483b704d6496229dc685082a104430b41f98316066c143837d010e02c403081f90c1e02e437787e10f7624ec35e8d9b1b421a8429d855d1a511af6342910f010e062c03080b90d7a0ed438682d30dde1f843dd86eb100a1e1c0c5837d010e35a4103470d872201bc043818b00c202e437787e10f760df41958013071e16ac16982811b7e081c1058d8d0e1a38ec0a18cee8d7b1af41698685221e01bc37787e10f761bac402878703160df404380b1040e3244350853b16ce156491786bf1b6e0f5c1dd83f11b5924ee3428e191c3e1a8449d82d3245e36ba0fcc0b10e5a186c03785ab245e07e41698d8083f3062c043827124b20edc0fc525980c202e437488030f1a49441098e4124ab1ebc6a6525180c202e437488030da201dc0028280a45f02441159227851a03320cdc287033637b421691529ad31a343428c910d4214ec21983d717361afc9508408992338946dc83d725420fd4648419b850e01841be9227081e021c0c5860f01721c2c6b486ef0fc21eec917819b076a062c2078dbf1b1a33bc24a8e3aa45f062c2078d9b1b1a36820cdc6bd0d0a443c37787e10f761bac402878703361c2e16982068337062c20780c506fa021c6c6819b1c4a35946dc46bd8dd62014385818b06fa021c35e4d6986fa1a1470c8d911c3e1a841698daf251a35a410589fca44f062c20780c5010e10a42168e111b2209c405c86e90dd6200c40286dd0f0e47741eb800705a648566d792a10456320c118809aa3bb0fd464192a11c570b4c6d74c7980c2001c16980771b5e082c9468d68850f021c030837508260e7c143872d0c1e38ac6fb818d18f138ae1ba82870e5a183c1cf8413010e01840c58c7981721bb43f9877f12eb0dd41bc837f06560ccc90892151c550a1e1438df71b1206348a9841306fa021c03084291bde0ccc4ba8dfd0b6637ea4bac77d0efe20143f987870dda0f5c05c83f504d61e1663f92a11b510a1e209808700c2062c143860f01721bb43f9877f0dd62014385818b073e104c1be808700c21af41bc42878852062c062839f0826021c0309173017209b413882871b020ccc950822b06f231e4118878507ea25d470e517380c21bb43f9877f06f2062c043833305a60a1a1bed2b506f91c46066808d02f10df61be91dd22e61c44880d15301621a2c3f18ded060a440431347118e22454a911c6850a9e1a34323863b0d160c14184857906321244161520b9bda128466e80f503124682388c71123ba47fe0589182a2e7491c1be91ff241645ca90dc1590302490469b82bd0611482e05886850e2247742a7855100c20e7c8a98c758826186c2d5920a8dcb10841ba80610dca0cac1999211242a31d41bf52118d0a0fb604983ec8dcb108403086e50701482e8f9837ea3ff0dd48ee91f58e5a454a8f9c77b23df200c8f5c78d087947a618283191bbd479e1cf806106660de28eec71123af10bc8a9437d86fa036c06880dd1b92474616991c6a39f10ac70a51cb80da03328e3cc8b254236ca396c6430c761cb28dbc3ab086d467e049868507da0cdc01383e9019a039c872437d85a60df28c1c6430c76186c8ce85cea2eb01ec705d23b035537169058ce89b7f062c04391829ab3018430d85ab1c1638d26a7c42b085e387a63ac39f1c411b662178e3686fb1c441be83cf0db231d46ac8d4f1a76105c9114d4f8842104c71b4c75879e1afc2098db28db31a14213809307da00cc11786850162109c2a7855101260fb419b832b07d20fbc1e786bf1b5a1b641cc877b10061e3421b8db286fb36fc1be8417083a38821becdbf04ea062c388808700c202e437687f30efe1c041be92931b6231d46d784a11a9d31d694983330db301846d9839f06f10df66df827503161c448cb837d0db21c440c58275010e018405c86ed0fe61c0463a874f80c23644250874f199d31d613a806101720244058868d0d0a1a2c115823118ea1ba4401874304ea371410782828db309d4043818b00c202e437687f30e4a1dfc1ba86d91b2648546e3820f03ea004c1c046d9810e018405c86ed0fe61dfc19986d906f20e7c6ca46d98666018405c86ed0fe61dfc8ba437d8122021c03080b90e2202c494692a1045608bc11881ad06fa1b648cec68d0d0a1a2c63ac42b230e153a36cc6e910061b740438d69190600ec04b437d810e018405c86e910061b7436c803b06fa01842da820b05011b6637488030dba021c36c8c74a32f09d4043818b00c202e437687f30efe36c46c091971b5e12848ce519780c247ca6dfc711232e38ac6df84111c6d36fe6df809123a2) (ReplayFast.packedGroup 6 0x37c40478167004603e41f4819b1a1e497c0e48061081e10a42168def12ea37b20fcd2b5033602c4347868d0d0a07e41ea87279a2e1afe0478167004603e41f4cbef01990f5695a81f9033602c4347868d0d0a0f541f487e31a26023c0b391cb01f22fba1f4c685256a07e4396910f07aa186c2d586bf04da02240cd80b100c2460c391853b01721ba4401878d07d2364c71483b724b10fa695a819b03920f448738439076e39042ae8d4c87ab4ad40fc861b0b561afc1368089033601843428413073e1b9439180b90e4e1ba437688030fe61e343bf8b2d0872347471283ef011e0fa20fcc19b085e1c8c2168429081e032406286bf04da022405880610d0a02e437687f30e0207e463c893b1a2e45f40b383d519d131e60cd80b100c21a14689917d02ce338c01780ed164f338408f493b833602c403086850e4e34548be816719ce0f56076812083f31afc044826d033610bc391840f00c202e437588050d7610b421480c507aa24ec6ca81f91c410f56044819b039202c403086851a263644708816703660f5407680f9002a00e4659493b833610bc3918429081e031405886850e4e34546c9870da2fa059c67380ed22f51afe0cd80b10d1e1a34342893b0d7e4a4c6d98d050e1a023c0b380f9164e472c5f7c0e702f92c9e0cd8d050d0a023c058816701f232ac01c81c900c210a4216874f0e6a25d61ea837d873e0df403a47bda3721b4235fc93b033602c43de872d0c3601bc1ba85ab245e1afc6d98d811b7a022c2088271076e467439192588f7b24ec0cd80c5085210bc21687bd0e6a1d3c391827103f124ee06880dd238d07e6045840f00c202e437687f30efe1c9c0fc91f08e6b066c05886851a261cd46d747bd833602c43428d010e6a36023a7c19b01621a1468a8db10e6b47b40b34727833607241e8870a8e47063c0c98cef22fa3472385c08b073e0184363c0b91af61ba22e9cdb1251a35b20fbc06101161b1c6fe419b8336036c06e8dc903ee066c06c870a83ef066c06e80d101b637248e88df083d707dc0f5419b8336491a1bec6d110061dec1bc419b8162066c1be840f0e1a174c386840f0832107c3428e311c42467c2a7470d881e1a142098417082214ec69d854f0fc6467c70845d39a4a454a1bec37d033645bc1be819b252637c41698db286fb066c058837d0316486a1bec5d303360df4172910106fa066c2e9870d22a647343728de48e1b0df41ba819b01620c2415e863b0c8a14c4257437d86fa454c2e9819b25261f8c870437d8ba60df48a9819b25261b943938df68dcb0e7c05880610d0a153c2a88c7486fb454c1cf819b25260df404380610dca1c3469b471f87ea23ea386c531040e321a372c19b0ba6186c2d592930a620e7c1be808700c21a3434585750dca0b4c69646e58d0a15743d7892d1995174e0cd85d3239a1b948a9842d1bad1b968a986450ba6066c0588309057a18ec1ba842f095d174e8a9819b252610bc21686d90ba6438236cc18b031a37da2e9c08700c21b6405c85d30dca09b46e846e583364a4c2e98da6840f1a34345855d0aea081a36cc5d308520e7c8b98dd08ba710b4217819b00da18ec3228619040a0acc25742f59a0e34da103c68517ce2f8c11282f51b51066e05886470c76066c182830906320b0c103840f0db2454c39684a10ba51b662078413244614ea103c19b0e1a081c0cd80b1060a0df434686850d16488c2ba86d91a52366c2ae892d193d1b6636c80b1060a0c64172837d0c661a1431d868b0dca327c33e893d107624e410990c48e1b02c48f446e58e1602c4182830b0dca35da385c0b1060a0c6469946e5810e018413980b90dd2200c38a855d0355081e8a980b103360c1418c8ddf033610bc36c842d01620c1418c82071bad1b660c681811a91081e0cd80b1060a0c646c3842f033602c41828319040e3792307c26b22fd081e0cd8429018a02c41828319010e081c13586d91bb60ccc3078dfc8db316cc145822b1b79183e058830506320df4043877d100a1e1c1eb83f51b4e4a8463e4207873e02c418482a100c202e437486ed10061fcc3c6877f0e4a081c700801303f5081e2d992548337066c6f8819b06fa02c434286470c76081c30791950db2385488784a1058e442471b923105462b6c3088ad68db3108471b460f881e1a142e992cb1c86108420e87231275174e20786850e5a443c38f8e30840f062c0cd80870162018410385d3232a183c05c86ed0fe61dfc3808e370dca1d3c103819b0ba6062c04380610162465430780b90dda1fcc3bf8e370dca14c46df8dc48ba70df434286430c760314215842f084e1b648e78d951c42174c2da8bef17e617c41759197164e0a2c11542078316021c030819b040e1c3430780b90dde1f843dd870b1c62062c1be8d8c8e1b02c4396806f245e36546d9827103663562103c18b0336021c03080c5040e183c05c86e910061b741698db30e6a471a385c18b010e018438580b8840f062c0cd808700c210a42168e211b2a3854199827101721bb43f9877f070207e62d98e348337066c0fc840f0826105c20891ff1a7507e60fc819b010e02c4030868523ae153c8ff85510c1e482c1cf91f3040d1af63be8287900a1e1a0fcc19b016207e420984170822465469d41f9833602c434686850d1607e42a791950c1e461c14346178122))) (q (ReplayFast.packedGroup 6 0x1c7c06b8d168ba70fd468b453b9a0209c40328d15011605fc06580c30c36347c68b85ab0822174c94692a1045e33f463681ad041a14ea2e9cd151a2e1044065861b0b56022c680817f0ba6038467c45d39a0a06cc1388065016230b405c86ed1a161fcc392813f03f60a8c661453b81ae0a020e4d1530a7636246f780b1188e07240cd80bf018e030c34686330c8637c46fd85d304424a34950822f0f0a35842d28409003a0fd4106808113ba0ef42cb8dea8ba714ec6f78df10822066c065861b0b5637ec6c48ca700ca02c462381c9010e05fc0fb8727050208346b0804f0712438a29dd1530392021c0cd817f0196030c323863b0c3616ac3858d931c520194138853b058e339c151869f1b62174c115820d05161b544cd469f854603d4138806503661a7a29dce2106ea05fc0ce8d3d112e389429d80b90dd2200c3c687af07661254711470b8d1e1a3435c870b03ee0b4c6d98d2d1b02334c20880e11b7d1c8e26e85788e1704bc0cd41c98336032c8fa419ba2a6066c058863b0c8a1c2c217842d03921c8c61641c983361c2c216842f016218ec32281c9188e1c8e39a84ae8e1702441178025245d0726043870b03360244115823125424a348fc81c9234e1c8c39a86e48e4702c462880b11872315461a8c2104e201041fa80d70e3f480c04d419b8336454c385c71f1a1e063c391870b19851c7e0c581890db23374385c4a10391066e0cd91528d3f4b040fd42a5829612aa0cdc6470c76066c16380b10d1a1c7c1528d0f1a2a30b46808cc31a2e01a407482a30dca10b4066808d12ea1c2a276c69f09d91c7e0cd8b270dca01bc1ba842d233a1a34342874f01d20334046840905a637bc6e58df10e3e31fa593c6470c760b1c058868d0d0a30f46d48db11b02334c03480e905461b9421680cd011a2274444897588120f4444146e58c7619140e484ae83371b940cd893b06fa1d3a49dcd7105491d3e05882d3188d066e03581f701621a34345874f054a34546168d1719f203a4070819b0e5a0334250808d0e1615d468e840907a2157447f474f8dca1d3c39684a1127602c462e813f1bc924ee25083751c0a1a2c34684a10aea01ac058868505a6311c6f88d3701d2157449680cc8e9f07dc217842d0e9e066a44bce2101c234f23a7c6fb0e6b18ec322814109491c9e6f880e11a6d1bee0588c3101c23152372c0b1187a0df6347868d027205da0fbc1f704da09ac6c441f7965a36a20cdc42d23f210bc20791db01721ba4401878d033607dc1be82a10dca0a946878d151a2e33e468e81eb0aba0f4421d46e5881e10b48fc80b90dd2200c3c6842f05a637c469b8df71bda37ec1eac39d0f5d0df6207842d23f202e437687f30e4a0df46808d1303660f540fd437d881e10b48fc80b90dda1fcc392842d23f20b4c6c48ded1bf606cc2d981fa83ef1a2c217842d0d1e0c8c31d8645028612920cdc6ef0fc21eec2078db11a0a36cc6dc8d2d09de157429c40b18e4e07dc0cd80b1060a1a2c3478309055e0ca20cdc73503ee02c418482a1060a0c2c1be91d703350bb63f086fa83371a1404780b102ce03b48be819b05da22640c88d4885db331c0c38cee839310bc396419ba56a07dc39380b106120abc94982ed033602c40fb830900e2494a0cdc19b0392089468242ed83ee1c9c0588309055e0c14347868b0e6a0ca4342808f0162059c076802f03ee0c2415e82a1060a0c2c949806d00c20df417680c1081e02248d680b90dca331a39ac1f70e4e02c418482af0336342a394c21f24c20c641614727a48e07dc0cd80b10c8e18ec18283090632496c161470d881e10643f18dec8dcb018437687f30e022c9a0fcc1f919e913b627684e521a107de0fb924683d332ec0f48da28d7f0ccc8da437d8d1e1a3434286be85db334c44c8d2c83ef07dc8a941f98be2334a0fbc19b01621a3c3468685256a07dc6878df1011e059c01180f907d2066c687925f00c2103c214842d1bde37b4199837c83ef066c058868f0d1a1a140fb872703ee07e40cd80b10e160bb4386872d0dca467429d470d833602c403687e323964474689828d24fd1b960fb861b0b5607e495a819b01620184323863b0e5a01bc8ce922f223a1c8c0f582c722fa340468f827104261ca2176d2b506ea104c1cf872d0dca0bb2385c68d0d0a023c046809318da102438f8d1485db066c391929300da4ad4058806123964474146927f1a3a326467c41f7833618ec322842f085a1c2c0fb82ed1a2d1c2e0cd842f0e4610b420780c9018a4ad405880610d0a1cd4689808904da45f40b380b919c603b437687f30e02047c63c82a31b2107de0cd842f085a10a431d864503ee3454176d17d095d07de3869293033610bc391840f0192031495a80b100c21a14176917d02ce00bc07682010b5637f40fb878104da1f84669870302410bb6045870d25260e7c0cd842f0e46103c06080c5256a09dc0308d0504da1c2c05c83ef07e20fd43748d1118da200c02b80ab0da20a2c68f889705da086403b470d833610bc3918429081e031495a80b10d0a24ec6c9874f1a2a09c4044870c9277066c2178723081e031405886851276059c017822f12ea09b4596c2711b0125d6199808b073e4ad403091b49277066c2178723081e4ad4680827103ee0f562d98d1e83f34ad40cd80b10d1e1a3434281f91a1e) (q (ReplayFast.packedGroup 6 0x4a4c0f4822b03f2063c031808f0d1a1a140b3817d01da039417e80b902410bf6036840f019902e638187e10dde02e20fcc08b001e4a4c0f4868b0d1e0c940cd917d198e335418681f905fa106488486d519c507e694980671182338c36a81f8845745f40588c3f244230a4618818f061a08ac61280ef016245f4614806324f508ae0588c3d187e1a3c342816901f2308412e9157046a49ac5198199147e17bc2f984ed18b90726007819b22fa056405881c92496311c6f78dc1029637d469b8d8904ca060c39281eb9be2037c045822b0aca46c437441c9833645f4392800f016207246288d931b8e490c69e8ce7028a0a8c06f830d196a01140a586fd1c46200c38a81ab0aca38820e4c19b001e45f4323863b058e1a2c347832503d6052c31985a28173022c0e480b91b92037c6a042fda2fa331c66a818501be0bf20f5c1eb02b206a41e9808b1b0645f439280b1187e48846148c31031e0bf618691aa808b03bc08f400f801e066c0228def1ba2056492580b1188e19ec03680e9028a32c4077814b1bea02041c88d370306018c6f887270822159417e81ff005e454c8ab86d5019631d46f642fd80c60a8408f91ef0df90116007929300da066c8be81590d1e191c31d868b008a0c8c160927f0352459c0ff820504be0bf400e802f0b5605a4073808122ae05441c880cb02fe06641df8ddb02b206a40f5808f01160f4c1ec80631a66377c6eb8de501c2332c3d743d9a2fa023c6748cc719de338c07087af00ce332a022c00f00da066c8be81590c76191402281a903fe00bc8ab81991a8a0bf60079293033602c46288c3d0db217c463240458d16187c022819b001e052c322917d0c761b542554045801e066c0588c510db231940589293187a17c420e826d22fa30a40318c31030a022c62a86fb01721bac40287310f0e011493f8231044e004c0d883d9186a0fd43978c20808b1bbc3f087690dd6201435d826d016245f461480631862061404582a1011e1a1418582fd0d4231740cc919d02ce49e462780ed01f230d41998c250362011400a46d9816230c40c2808b252601b404786850daa1b642d5861b0402032c017816683ef02c4621400f8336003c6f780b1188e1a3c34681f7254205f40a28dd083ef022c69b81592496060c8be872503ee37c4393841101721bb43f987011ba2060c0588c47028a4aca174c2e903d5003e00791528cf70134347868d1135174e20280aa801f066c8be86470c760b1c3bf815903521a3c346800f254210240be928b028a07ac6ed82e987a2336433d85d2801f066c8be86470c760b1c3bf80e900d21a3c345800f05d20c8c148825f02d2012c0a884cf010119ee1518d868ba7174c54c42e98efe18cc31d868b02960ba42d1c67b05a10ba63bf80e900d245f4047868d05d2012c040828b015610141de86e485d31a343bf81450d1e05f2007c19b22fa191c31d82c70efe03a40fb800f011205640d4868f0d16013c871839105d20c8c148872f0462376c3a781eb0e4a0f4c1e88cd9031e02e42d186e90006200c38f878d0872322a174c77f0c761a2c0a582e9224a0b42392c06300ca333a2d1c0b90dd21bb440187f30f1a1c0421c811f05463652174c04f21c618cc321927901961cb41de828b0b460772007d17d1b623604696923f19a636cc04580650546104407080b90dda1fcc3808725023e0194076800f22ae07ec06582e88eff05640d4917d011e02c43428c3918a230c4614806504e2022c0c282a3040e319420e85f1187a498c94692a1045e08c461a8c21005e034c020871f22ae0f440cc8adb0d423172103c08b00ca02c462a86fb082202e437687f30e4a081c0fd81ad036608bc61e4207816216ac30d842d18c216cc627419b840e34540cd929312761b5468983330832343c682826d23b6345c68f839d19f2019c0c280e101721ba437688030fe61e343bf837b0b56186c21787af1a391e1601983708ef706d40f047478252041a386c12f0955081e923820722a51c2e1c484aa840f081c0cd806d016210bc36a861b0b561c2c6238def1a6e1c346f887271bda37ec074806706660e741bd877b10061e3421e84390aca0fc46fa87851bd51c2e0cd8207085e186c2d586d52526476c0c5870b1b62388444b8e111c5209b40338413073a1d1a385c18b0336081c217861b0b561b5494991db0db203a4169870b252601b46968db31b7a36bc070839d00ce0ccc1bd877b10061e3421e84390aca0fc46db8dad0f0b01441e080808e9f1d3c6a080d718e11d3e07080d319151cd6347868d22d51c2e20c91b28db302c461e86fb18aa313c630826d0822019c19982f5873a47f2103c19b2526476c36c82f51bde37dc27791531bee106c69b92930daa37c43938ded040e157403383d581721bbc3f087bb0a710bd60cd929305ea0b4c6d842f5a2a61b640cd929323b61a7c36a870b0e9e0bd439a8ddf07aa038469943d581721ba4401878d1bca0b4c6968daf07aa36f217ac26d05ea36e46d984ef040d1d3e20784191b991cd631d864502961292385c0671c551b5621687e28d3f02c41698c3c8ba70bac56244f189e213ac868453b8dde02e20cdc19b248d08ae208922c8393104405c80e301c234ba0cdc19b018605fc0e48d0f1a2a3404045806504e214ec49d8d21251a4a84115841d19fa31b411880410ba6) (ReplayFast.packedGroup 6 0x335600d81da8e2314bc88d82e10e21334e290850a999f0f6c1f6833721c9332e02c81e0998f332c0c48cc69997332c7af81911f3d332e0c7818b03263d8a663c18d03163dea3dec37b0f7a01da661c03f00c6034c04b80451977476436e4cb58ca60782659c52902f932c63de80749957152c22985048aef13742b8c5770d2615c2627c097189e069a0f1c64f037600d42c281e2994f063c151811e993f114c28e85410a09326606b804307f6026a3f8c2330fe117062dd85c10c9d3246293840482cf059c82f4c8b86760daa641c44b090107ce0d782f1232207ca63fc22b048531f620a86f086370c6c34e4c79806e0eac1fd807518eb1ccc04c4c71876a01d436d8731087931b6288870298cb14ac34e4c61833e43b21abc4c108960d5a62ec565086d3166196837898ab0b8c12f4c51834e0264627d2130e2d312e19d836e988f146c3444c438dee043261fc80900e530f614c8c39a25a0b5261ac3fb013130c614c91410ede0c3a616c565034d095e12b869c985301ec404c8090da1309619a836a984300cc1b64bef8dae2cb638d81a6964f001c1bc4adb8ab6069c17bc2f7246524ee070893a953311ac08649758d2a189a49dc5650de246ba460d2332556057a44bc02503b521f60c480f52465205e3b98688902700fc04b481186b24452407c35921ae4452406c60f23321bba405c0f503021b8437191e30e36047c0d282a106160c02404d1d90f8518be366862e900b0cd41b74803828a05ca3fdc2e304b91fce37091e324651fc613181b123ca089a3f7c6890ee60c4219dc33b0672193a3f6c07323261bba3f4c7570e951f9e39287950acd1f969098096858b19bc16342bf857e190416247e3831a468a174c06105d10a0603282808fc3034c90347dd811621f23ebc2651b3d1b0e03386c28fa703748db47af882a1eba3e8c26723ed1f2e20d91f08e9b02143a647c98ca243c23e2c651220d01160c180448f87060c6bf46df83061b7a3ddc0851c391ece05890de8f5701640ed47a9876a44123d3c68521e901de030807680e70184039407980c201e203ac06100e901ee030807a83e701940f9409b810a026a113c089044d057e043815e86f7019c1bd4097810a025a1bcc06706f10e06033838086ff019c1bf41fb80ca07ea0fac06503e9048e0318122824b018c092411f80c6047a1ebc08b07ad02660428098813b021404e43dd81160f720f4c65103d11e863fd87ec8f331fec3e847978ff61f2238fc80b0e3d1cee405873a8eeb1fcc3d346f98fe61be2378c8030de11ade40186b68ee71dd43b947678eea1d9a3aac7750ea91d063ba87408f2b1f143e1478b8f8a1eca3c3c7c50f411dfe3f387dc8ef31f9c3e9476b8fce1e2a3b4c7e70f951bf640b86fc8e9f205c3eb44498ed6112239fc76b0fc91cd63b587aa8e631dac3ca472d8ed61de2362c7e10d891ca63f087ba8e4f1f843d4471b8fc21c6a35dc8050d751c8640287208d13204c344472590221a2238fc8090d111c2640786888e072034344462f8fe218ba380c7ef0c5d1bf63f4862e88931e6422446c58f2e112200ac6c500291b0636080148d771aec00a46b78d6e005218fc0d900c20c7a307c0650c1d1bbe07a806323911bb629691348dd7199c8a643e581260f92055c08d0155169632985a483ff01b40ff43e781260f9a1f5c09307d5080e0368202840301b4100420580da0812117c091045d08b6048822c8907195424145078d0a141a284c6850a11142e342850a8a0b1a14282438f80de0e3a2d4c6530b51169e32985a6890b195424244818caa1202243c655090d020603480808cfb194433e46818ca21a0233fc6510cfd1436342850c81730f3c05c46e9816248da372c665227d1b6602790e28dab02c462c46b98162315233dc0b118a118ce0588c4e8be702c462545ef816230fa2e9c0b11879168e0588c3889db02c461a43d9816230a21e9c0b118490df60588c2c864f02c462343218162318218fd24500e50bf611881da85d315941da917484571d44103c7e70e7d07e606d921883d71ac4313417585be09620b9c1750d3605ca0f4c4cd21e107262a784530a15066e1938695063d059e80882a31ee502e600786470c7602e48be87288173003c05c928303ee354c025917122d202048a9804b001e0c2406580c3060645a4346872d077a0a2c2e940b982ce02e431d864706fa0b0a0b3c1f701731a3c346916b054202e40078319060a067c0588c3921be354c058868513f21cbc61a820d18c102e6347868d0d7202e2090c8030e1102e60078319060a4aa492080c30e6a02c461c8c3d04d617c41038c64801f02e46ed80b91ba2066c00780b903ee059c33d806902b2191c31d917d058206a4345868f0642023c34682e9252607248ab80bf033207fc0da8259015605f40a38120839301a401781fe82cf066c33d8069017245f43468167017e02040f48169039205420f4c68d0811059e0cd867b00d202e48be808f0d1e1a34342816701f205f40a880e5010207261e08404817302c40e480b9188e052c6fa819b02b2492c69b800f1b8237bc0c18063252607a40f540b9801e066c05880b918a2371c69e814501be0c348be8ce7196a03bc0318d3d248649ea05cc00f03924a4c345868f064a066c1158145029602e40cc81218c7645f491e40b98336003c345868f064a))))) (q (q (q (ReplayFast.packedGroup 6 0x12928c8c5110a6613ca8c3c2e3015209728c1c35106be00d28bfc607039e09f4123517189ae238a865c5830712173a820c7f90e21219e046808f02e51c4688087111bea3dec049809122e221d48658e311272219c486904112e5219e2958866a197432c8bec093011a451a8bdc51705e6372a8bac6b30c41432e6fa871122e221d44838925129a02448ad86b310a625cc313822304ee432c8228243041a3fea865c517219545ce0e7859ea2e337d46f6516f8cce19f28b5c093011e459e2918508a2b700ac0ff514d8a4e3e7a820c22307a24102380c70110b31e1c23747118e222162433c2e110cd451e29784088e2303140618021011a023c170817902e61c44287810905361d5434489078c12241a89ac4cf09513d8e3fb9141053537d61678df51ec61fe442c48678caa3472430c29b0eaa200433b485990b219741709101220a219c4308517096a19dc3fb879b011a023c0bc81730a46042471d8862a24718044385109811a0064048802b03c2097a883c7690ea11fe616f87f8a20b0234047852d022e05ea880c2e11c2943d6084817aa1e319ac38549458a4a2512873d12105313d8e1678f631be9438e17990c4a1c3073486fd0f70531433e0e681d310853e7e049808d08113e6e2bf859a9ef7030c0498309001d3dce25f8578920f180c4834f6385c203140618021011a023c70a817302f21c4408481170a1e148c14d87530eaa1e1c7b18e1711f238ec47d4f638c121a22720c3d109e538ee22184709c63024c047851f1c8137d67188e3b1ec637d443a4f63811a00ac04782310f5605ca718ce3110ea214c71d852f0a46243449c8093012225cc0e6822307a23f627afc4711e770a6c721c7550f453906226850a9c770b8471bc08d011e05e2718c2e1011a024412f4e2b803200ac0ed4e29996a097a712c77f0ec9388e38487690b3138863bf85f69c3f160c3274e1d84be386600c802b03c1340668085f69bef220c33a4df58d361fe604680910ff1221e32e8886911b448c40d4887855219dc441c6cd10011fa6049808f0e67114c2854683806e01d439987ba869b0474046808f1bea37dc1a687e90d061a4c34a81788fd30d340619133023a0314010808d011e0b9418082e10e2238540b981790212143c29187e9110e22344418889088612d42388787113a180439247e98cba0a6c3f482a89c2f23fc25a88f88d071a0c708c2e10645380690b876e8d071a0c8998e011c2a385c7088887096a223270bc8b1096a22e270ac08d011e14a40bc4e018d0644cc34d8e011c2222c425a8d531171384632e808d011e0b9c154875902e64504702c1090535380634d9133110e12d46a9888c8d0702440478f9b20860b4c831434d818637dc6fa834d0d2a0b8c17083010d0537de046808f027605ca341c0910d062284465887505ce40f41118972869b37d4899808d011e05cc0bc8109027604e4349850f0a5e148c341890d127224942218093011a024414d87530f0e11d41a2834d12e60f4479d8ee12082088c3a64df5811a023c09e81729be31e8440d4def85be0a2c194495392a611ba6f6c6670cff1344357867e9bd706f41004de5876208642cb89cc9bbf464c08f4ddb80ae02aa6ebc9eb13ae0d1c4e34dcd8c0618348ad4dcb8c06088c403922905a937260e181c50c9d371e0da82008d6f01940d786b69b8b086c80c4dc18cbe1a9240ac8150fe936fe86786749b7b0e0c01a4db180d636c26dcc57f0b3936de6db88d1069224026dbc34b068a237a6d9d26908a132c665883789b6301bc2534daf806e0fd404c4dad846a369c0fc4a99808e2a626d4c6f90219369e3f286d29b47018c8d04da1884216bc1bd4d7b884a35ea6cfc18323c204926cdc4bf098e0daa6cac0e70155184689087708a6f14dc30886a29b270bcc22890c10d4d364629780a902f936362be859a9b13137c29485729b071abc34e4d818a4a1a724b6c5250901259e355867c908b360442289670d5625b26c0c84509a2259a6bfc44d090135c63288d709af70cf41c74d778f2e1f6a1b9c0a904c10da61b4801f06e535c6355869c9adb015c2008d69866e0daa4b6c8450f92259a4b0c7550531254e3c3872491c7147c2268482908b25843fb896d2502238c422895292c3238c4a987d912c233be2ff8cee9ab31e6c3e385990c5a11ba4a2c44b097e120a48ec2eb05b1238e6a2891d11c625b432c8d59128a12e433b45f98c06201c3a785f89a7b04c4683c66f095d24764b686591a0e35644a28d3d12da196433b84b5123a35961ae8d61889612126acc5291aa625b432c8d069aa71ac42bc4d4f85de0aa219cc6490b4a445402e833906d5353622584829a9304ac87448458bc621126a2c7f71936343a6a0c3610b4d34f60848d3b9a1e1d8c890829a9a6f1ac434e4d338a62141a697c66f026213142544d2d86ba4452694c5870069349634a861e89ef14cc27b4d218cb219da68fc7f70ced3476359869c9a2f161c2c280349a2b12d48a3846e9a27114c28347b58f6a34463b38d0f810e022416d4cdd8a263372685c1e50621341e25886769a0b045c2414d018efe1c2267ec14902ed33e6403922905b533d6934867289b3136489f4cef811602246704ce9a4d219da673c7b119c749cc33b4ce18afe17ea66ec44309f1002e032878323f64624900800b03e93366045841d0de1) (ReplayFast.packedGroup 6 0x194c1b7416b9cba1ef4034816b02923b9a0b5c7bd0ba2397478180bd00da01ac034856b0ada3fb40a484d703ee3ac47318c411d1e1a740b58e7b01ea208c135827104ca3b0c76d8ed104960c5c1484823872601a476e8391004e005c1b583ef104603840358e630306104c6d1502b819201b40348027242202e605c867a9fdb397403492790f7923de6db88f7068e2462781ce5d21421ef2737c5131c7539763de806f02922454937906e922b01bc1cf8fec8ba317449118949122a12c472e89430bb6196c7b186729cbb24542e887bd1cba488c7374ebb9e060e4c78b4e6f929201a40a491f91dd139761c8806f004e005c0a4906b08fa49b41b74915922a17449118949246e250c2ed92ae922b39742e89223129201a448a84b7205639bc78083971e3539be03685d12446252448a84b700d240ac75d806b1cde01bc1a1910d0cf21fdc3fa879b217e11cc220862b0956253c33792a90d4d40ae2e892231292245425b8e5d1eab0e7c1d290b29cbb174491189490f7a01bc0348f552056245425b8e5d211e3c2272ec06f00d2052476f923f1cb940ae262902aa14301bc03481491dbd40ae7aa806f00d240ac7848efb075a4aba815cf5500de40ac847d08f07564282815c3b9255d3d562e8922312921ef47aa90a72562488c4a4806f00d2245425b902b00de01a40a49266a14f174491189490f7a4acc48a84b7214e052472e50a7a446252403790a9214e176c4a152b38ba21ef491189491eaa4ac61b0893f0bc24abe2e892231292253c956cf63250148c615190869eab0e44013801706d611f47aa92190cde19ac90a502b9cb23c227aac06f00da40ac91890289cb339641da83b72151396685083b921491ef63de806f00d239647aa83b71ead49ee3fb879b08ed47e62ed927a8f7b1ef41cf91f8a557083c41e52a98546222a953c80905e14a6633384c90d5a449293dc5e11286396e936893e8f7b01a43de8e5a8ba301a42a884350ba249ec72d40098f0247ec87e9201001248ca93dc55124f54a5e1cb8efea52b47ec1c0528b8afe17fc2cd527b8ba249ea941c5830b4949fe324863d09553b6676c8ebea4f710d4911806924fe49ec789527f80d210d493cc1491dc51f8604387e0a4e30b7c68e52378cd64862853c06f214e19ac90545d18ba249c421a806f24f248dc1dc8149214148de911923724f712e42598117124149e61d183a50ba249c421a81492165174621a91f90ba141b68a0829e8ba310d40378f548b9b174431e85cca0d741ac1d8839920e541ae83583a520d949c621a8e5d24df0e9483e4e5d80de41ba21ac06f00d2397421a92679dbe3fb61db90729e23140420081728f77194c34e44359e223974219843524ce0edc037806d00d6005c012902d1efe3d5c0778fbf0f861bfc87e92130dae0bc40fc8fed20ae076c11882530f763d1a936c66b23d949ae32c86a2a4cf3c441db83b51cba48da12ac2550521367e15182711b3d48de037814921513c4672e806f00d23c442b28e909e233974034806f1e163c4421884351e12052472c8e9100d201bc0358e69030603bc0368eb5018e368c13882651dda3b5418c83049e2301a4037808b010e3c14740850124b13a26054840c9cbb0e7c1ce8431086603240638069246e3ba42a7839d073e01a41cd8f1b029239747399237248a060c27180ef0e6e48cc74486ff0a020a1c92d8f10a4cb1af41eb526385d6451292fd1c102bd496e19983d6a4b3031c0119154a4ab074414c525383a6181c2cf4e4f8d664462411c069010a022c4118e4f08023b82925c06f00d23b7c1ce8ee88f7b01bc0348e5d073a3962002c013000a1ef2739c06f00d601a4739839d1cd1491603780691d2a0e747484ded859e37b2921c3ef06e145ce3039172a4831444907523f873e0eac835523d8da246e41bc467f8cd20b2c33f523780de01a489490ab076e3c2a894c39f073a3c7a802c66722513f2e037806d00d23ad47e58215200948c6037806d00d20e6c1da8eb4a45f01bc03584aaa45b441c14c520b8192031c037806b2416153a911c4d12437199c89f521980de01ac22584aaa42b222c4a181ed1079482e22984aaa40f031c036806b057e19a433f8304a4070bbc89c830f23ff1dcc40f4ed984123b626c8c2e31b2147f61d28f82a3f30e947ad51f780de01b41d2821320513a6e1088e9aa3eb0e947e151f38a461a727e6c06d00d247cc8fa8ea59f9a084c75251f580da01a410682191d7147ce03680691e2e40cc1058ff0a3e3083c1058fdaa3df082c78b51ed80de01b48f4c5830b9d38a634c8e28a3cf1b5c3c0839f06f2001c03a51e584ca0a02361c6c303e9478608180fb02ed0cb6196839506f1477687d838ea3af10b41c751d18802473e19b83e4a39b03c40af51cb837e07fa655c501095907ee13581fa9183016c1b6837108fa0f2a39fc52107c232aa39bc18901ea230230ac0e50101089e11387370e7e18528e4cd0b0cf1471e8da864ea36f131c2b751b588520d041f351b38e121dfc2fa51b18e9e1d2a8d7c15905ad46b63fb87c70b3146ae337864ea33b18148ce51a78692468e2bf8598a33f04c43379135233d3d7e3158f5ea34314a42ba519f88a614146bd84aea33b0d1c2f08598a33317d48c286a2a32f196433951958b0644526b4c5a5222a01746b443ff8e121dac1ff51938cde)) (q (ReplayFast.packedGroup 6 0x367e327833b18a3162c01a4c438cb245843514c3f81a2369c039496d85624982413c4270a02153a3f9c52905c634da35dc66b0b911ade8fd83788ba318142cc447b8cb615f48d68674886b19d43f587f682db14bc0be416b82d605b403580691ce639b20b6c16d02d601ac1cf91fc872b14b4243431d8a26110c23742ed8632189a125c51308861aea0fac6a3218219da0d7c1af12d907be084894482d705b40b581ef03ea10d40368069072a0c7474682ed00d201b4746818304950e561ca84cb02da05ac1ca81ef03ea10d41ce8413096203bc02f84d1248a060c07082ed2466209c4a491e31b3e368c38c826503561b2c33c443581de01b40348f0f1d723a4c20c8333030648cc38392a3070216cc78b41f583ea0e541c88027002e10d4262836a886b07d40f7816b01de01a41f7840108f617447498183086917460b5803f03de035c922818305da314223dc1ef02da01a472a839d1cad10d63f9908e86ef18dc31884ae8637060c62142fd83b6169a17bc52f0815092e0d3818301de0bda0facebb03df05b41d2839f02d6174403681ef063607d4819824b01b20e7c01c80ef1f9a30fa125c43507220e641cf824b074a02c482c82531d2107d61cf83a503ea3d2c06c8039002e009478386ff24260bf404b41f5874a0e7c01c80ef00da0ddc81981f51fe10dde06c839f00da3cd49538f2e86370e7c8fa41f5835e082c04280d105e21b448ec91c50d6e48cc1bb80b303e907be0b683a5073e3f0c0b683a5073e0e540b580ef072207bc23d831b0f86009c00b836b07de00e437f921320d63d2a0f7c52f03dd1aee3cd846e83df05b41cc839f00da40940c180d902d600e407780c900be009c29183e52126022c20c83330f86368c37f87070d764a8c0f783808497092c7014395872a05b2734c06b00de129c06480c711c6153a653c10902e5310e06f8da297df0fbc1b544038e32069a18dc027002e100c18d48998306225e07792329013061c0d346f9832248ca37ac8e306d507e62968f0c82db05b4734806f1f7a01bc1db8fbe82db39a4037806b02da07e40c18f7d076e3dfa0fcce6902d601bc036806b03f240a47be9055086b03bc40441f99cd205ac06c806f00da0edc17681a70e3248e421a81f9205910d6037905682db174444b82ed1cd20edc1d5816b01b200e40848391017a01bc013801717de03bc0c1816d0632069c38c82910df23644086845d06d64242176c551086905b60b68e69112e0edc621816b17de03bc06c8039021201bc44c830b1cf61174296810d02fa1bd4176872f23b21b5c65382f11fcd39ee1c8816b1cd2225c1d583b718862fbc07788990616042405e806f004e005c848836b1b220a42621c06f00da40b25f7c06f00d63dfa44cc06f11320a8c84448979cd205ac037806d00d641bc8148f7d01de225c18583192462226244bc10900d601bc7be80ef01b200e41c880bd004e005c1488d91214a0ec48fb908d00e60dac369845d1885202640481f8863711ec1b542578a4210220b6ce6902d605b434d86950aea154406c803900de01ac12b831b00e61b5c38d81a7030606047b0431b85c20b8c05e889684af150492c425585d63a3a0b6c5d102da05ac084817302da1a6c34c86951cd201bc034863302d6095c5f78435107a39ec18d825497df036401c80c700de01b403590291efa3e847f5818304160c7c3f6830b05420a8c180908682db39a4037806d02da2fbc7a28f33086a3c8c9558f369e4701b40378f330d361a640348633017a0c6c41e8291041609447964dad8212313e035806902992fbe0b5816d1e4639a401c8bef086a01b40379029017a009417182e1045a4124627829120a9313e06c80391b592fbe0c180d9017a313c5f7823105c2225e14888971cf53c8e037806b1ee23df4791843500de01ac01282e3045a21947b4823504721a6c34c806f00d218cc44b8e911fbd3c1e07787c284ab02f412a4e7b9cf601bc7e5820b1fbd225e00b88969d2302f418d82909cd301bc034816b1d22429c783855100d201bc0358e69030603bc91991e30e3203840d350a780d201bc0358e6902d63a440c180ef2466478c38c8f0701c2069c21ac55d0869428604481b30d75423e01f906b81a60262815c52d1a99095e00b802504ae076a7f6c649090d3d562958f0d8896121a75dc06f00d23aec77d8f0707523c3275dcf031d753c4e037806d1e1319ac2e74f03873a4a5a47bc39111ed026e11f809a8f7b1ff433c416b8ba205ac0a487bc863b01b40348eb901c23a3218dc31d06353bfe379873108753b8e11190b89dbb01bc03586490c7a12ba48ac755053d174603485d1122a49bc77149158ba20e7c92545d180de41bc034806f122a3b7a0b5c16b0a6236c21cac06f00d211fc886839507363c5a23fc3a31ea90e560378069221a3c6a0b5c3910f7a17440b583950d623b741cf8399074615e423f909697df2fbc0394edd82d60e540378e589d8709ac90441f3841607ca73dc277041e3f2a1cac16b0ba21ef41c8806f00d20e547848f07074e39ec77d439580d20e441ca8f13072639ec780439580d20e441cd83951dfe39ee3588e7a9d1f20549404e7b8af211fe013801708fe149c1b54e6387f20f5a72ec3011dd925b610491e49047112c4b6456d80d240ac2f7456b830606aa18bd21d0535092e01380170caa) (q (ReplayFast.packedGroup 6 0x197432d8aeea70702541ff5381818e153c76e537f811e02340bd537d82fa03940a7537b821a463c0d353798eaa1464344537786c24dd619b83e6a6e74dcc300860314bd4dce5498609176d4dc69b886010c0629729b8ca910c122ed29b7ca750c122e5a9b6c44126d94126084904889cb176c940902d0fea42fc272930ca6db3814243536b838e487a9b4c1bb03b54d9e0e68298a6cb145c2888bbea6c70cdc1f553618cb21974579535f8cb633d28fcd1f90cf14d76172931ea6b712c40848d4ca6b341b440c53578a3214445ca535583a607444c75353a6a614542888ba2a6a72f9428c8b98a6a32b6459582ef17f14d3e0e990dea69b074c0e8899686c714ac053836308194d2e35991a0a69310cc2b35347a68e2c2428a8b22a68f144428c8b06a68b2e7428a8be0a68717844d8534183a6263299fc60314e1267e2f1899e9e2f176c78b8ba8a67b2a0c0e68a06a677196432d8bb2a67307344ff5337a5c236e26cfc66b1b3d4c0e2ff9302a66b10a431141af81be06ba999c2ef266615842a9831123fe44e2999c2ef08a24acc3fa8557217e44e2998c66d1b3d4cbe6008519175946163068ba9230a3702996cbc30a2a2e42995c6010bfe2e22994c3db07d610a482b82fca64f1acc30f532594c214445315323839a090a990c1d325fd4c7e3658674a63b445c8cb531b8bfe36fc8d153199752461498648598c0e1c7a3e6c8590f9926160e981d1130945262979148a62f144c28d8b94a62b43e48d14be38a26145c5f1531390324c32988c5130a362e6a987c65b19d14c36306865f0d454c2e22189529a3f1fac68f5309869635625c9c5130a36145c5c953078a26145c5f35305896a2b72981c603146d4c06214861ea5ff07344f552fd83a226623d0c5cd0b1607fa231c5f50fb61dfc89087a10e12118c14d4d298b5216941b28d28a5db182c97652fb8af6071c2d247c989a21f2297ccd7b0949387e3378e1ea5ef4a1c22852f58cde04c425452f38cde04c489a52f18bc23cca977c2fd25dd44fe305861e89b7136c89f52d18cb64b42977d2d307cd4bb613b8622a5d7074c14c4915922a1a22974c6ab0c3d4b9e94185cd1cb213ea972c1c725054b8e2ff92e285fb00cc00f82fca5a703049694ba98b0218342fa4a5b9752181c3028a5a97532a143048ba8a5c7180c3008a56a5a70a4496942fd86820cdc17e52e1922a1f3a96fc27704b14b7625a8f5ea5b718042ff8b0a9ebf3d7c43052d984120c3a96bc6010bfe2e7296ac6010bfe2eaa8a1d1430ce54b4e2148624a5a3175433a52cf8c0a11ea966c33d084a0f9a965c3c300a20f2a964c5ff0e3d4b1e32c865f18194b160b588dca58315fc2ff90f90b3546ce2bf85ff23654afe2c1866b0c9d4af62f385db14114aee8a186789a170b9c68552b982d623ca95bc16b11d94ad60b588a6a5670bbc68548e782d6239a87ad15521e94ac60ac82daa55f12d468a8678a5570d6474452a9894a192435d4ce18bfe3382953c1311e1d4a5e33082ef0d4949e632e8674a4df04240ac817a9a2b14bc3fb879b1a2949b6358861ea4cf19ac25244358b02196c21a50598b02197c82c525985d64a04925d12705a949161f6923f86820cdc88a41c5838a06dc2d24ce78cb212d467391f6a0d741ac40d523788ae00d291ac131094d48c625a84b716d948761ac9194a4134a1c33c51fd8fee19d278bc6591e2e1f6a8fcd06d0fed47de2219190a3eb115c32747a9825612ba23fc47f0f513f0e7e18474a3cf192425751e58c921d1a8edc5331d1d469e8d38c06a35b20743d351a78a662fd28cfc0e30d8d45963588574a2c318c434e5123896a11da886c025045d429e14482609b0719446c150a185b644b414c5059a0b217f2849c8150ced17f62c0860d0bf9424602e840c86b70d6c2064ce38eaa0a6a3b8cce30ee142367b184509a17342c228506f86b20f1a835d273250141663d087daa0af0a2c8ba505586ca1032824c1c7053d40b638f87f7250140a616482bea04b0bac9154feb8e3e1fdc8cb4fe7896612d45bb4fdf896612d45bf4fcd8fee19ca7e5c4771f87390c14f4f7d82d623526a3cf7d0ab215946a34fbd8cb233a27d0d2690cf13df66a1855d1c713da61688de09ec3008c7274d938cc2364a56dc18715b50ba606e82e89cab037472a447b8baa11ea7a5c0dd23cd3d16229919e9e6f03640d34e918bfe3a4272bc08d1cad026e020809a9e6b01948504f03874a3c0a799c5ff234d30d606b8c3489ef144427b4c7981ae31e23d7c0e10f5d1f4606f87d08f97019c3e5474d806e1d32413c199104d39a64a28e689d1314bc7444def8d6637ba6dcc5ff1b711e9e17791388adb067c183404580c601121ecc0e722c902c605887a6804700941178023018e455c8ed806b00d20f641be80f500de18cc013868501920fb433d84190ada01b42d182650312003c910923506113cbe30491228c2b012c30a40058b6a0012796c4c119053c8e0e982449e2f49cc33a4f0f899e129a786c5d9039e181c6c64f07836a080a75dc00d06f13a4e32682c28d87013c9264005800a1b0a0fdc42f033e153a0d9c1b303f53a461a58db89cb319b42c185c888ff11fc88647a988fe3c5c3d48f1a88ff11fc72c4e7b8cde12841614e7386960d244e24c3f806e30fa72bc06901ca43b272ac3b50aca10f26d3c44d0a0d) (ReplayFast.packedGroup 6 0x41965af8b71170251a45a94f6f8c16015c1b583352222071c30a84b1286e51eca228d3d06063c1c16882970676195c24b9065250e19dc56c82eb20ce413c805905f1db63dbc82e808b03221f5a832d06503ea0bac56c547b8962182c298947983ea4f6c351c6a30d52197c1758b4083eb19640fa54698a2e207614c860121ed0fce40e8795217e14642b383f3100d50de04a83ff09620d0c04a943716e230142ef8a06a86f51aca34946b16b62584237862b28674a1c33b43ff89620d0c1ff943696272c4ca198b4887ff4d24a359209183a0ffc5c154778b0e1692a3ac52d089a142c0b488e2a8e70bcc5534fb9a0c215947dc4b31966618345984b1396922c4c59b8b470a3251c63008ce8a8db44cca36546f8c022c22a36c0570152519e1b585850b492a966218e8f05e62a943068aa28d9f49dc5a28b3516822c4498685190c021b3a93bd46725010b7614b82dd026249da16ec2dd22da4964601860d180d0b7616e85170a3249645c742dd84aa0bac16e87630ece1e7440f86a70c56197c2378bd6a8d330745c18bb907ff180421983fea8934e5ca349448a8d7145c28c8b90a89330245e68ba50c025122a34d469183a2f7c5dc86010a2e33e2a34c67928cf1fdc64d82da87fb18041fe5465842a08247585463a26635b2a30c16302ed07160e2822ea2f3083c8bc545f85a241faa2ecee920a6083c80c545b82c2043c0b94927924e25f425a894ea8a719bc22b82950c9d120e17586a4889f14b422780350226120a56cc76b15b22cd2a26d44d14362e0c2ef8c1aa89b2d6c4b0831d13fa17745f9527b8cee49ec5ad5397a8a651349cb42c583f6153c0ce82c4825b04b40a754598cde452a9a4d20917711a063fb87ff0f361e54340831d16be2e449a48bcc8d032f9c5cd86810acd515e0549146a8ab04c415f4f3d9dca30fc79e5395a72a2b4257bcaf716022c7c2598b3495ef2bdc25b84b515f5514e5c18bdf0966302aa26c4b7096a2dc2a1cc2eb22c52b6656c9438953b51348cb87f70f360c748718a9ca8a30bac16a4ed1a00647c4768544f85e62a6aa26d0e3153545b617582d522da1aa256ccb2b0a662cd2561cad915862b4455987bf15c5512e07d80fd0c9d4cb6996900304263b42a24c51b19f1511e8aa8172a88b148c2824aef956a26bc2ef8aeea88741cc774907d1e7e0e7c3a6544185320bac61c543f82ca116c2a68506a87b20f42ee8942a8774f6c94b543996222cac58f87bf160150de9048c0aa12f10cc84b5435896a4822a19c65b168534de2948d36a863116c283542f85ce30c2996c21104363ac284bc3450966425a835d06b24d54c46988932c87bf102466783df21e54f0e2218513278550b633585caa33b15fc8ce542b83a64a3aa14c16b10b9509e11083cf0bf5509605f8306a84715fc2fa4ab98a26146c55c54218a2a33a2a0fc2ef061d1b2e3658450a82b0d2ca0a541d898e354a9e1d3c3100d506e909809c89b7199426d5419a832144c28a8b8ea8332f0428d8b98a82f14c48b2541586922d428b9c3470bca45caa08c6b306494c4e38f93129b6750446d954138d66447419454118962120c916c1092255166e916859aa81f19ac3278c518b123142a06c13f1e1d502e2f18a06a8131cc438e50938cb2424a3dec7bd0b35279e28b89e6a80f48b46dc54058f2e1672a01c389078550062298cd2a7ff1cec3b753fd8c0e17fc54853fb9a3610da3dec7690f794fe62f189a0a7ef17542f18a009a3f197468f53f58c0e17fc5344e439c8611d29f0c6ab27c14c1e9838bcca7e7029c0b652fd83a64bf29a0c1d126814fc628b851117854fbe0ac8176a7db130c6a653eb8afa1faa866c1cd04fa43329f4c4d122794f9e35593e58cca4f8e166867ca7c3199c26191248d0310cc5b344cd899a1a029efc51726494f763d393dba25e0a629ecc60d14714f5e0e88f9aa7ab145c2888bbca7a7074c7cdd22d1f353886384857f1c411846308829aa7a307b42db53cf827605da971d121053243e60e689cc94b74b8c52d4e91a1f23a4284ac4a9095610ac2a74f43868a425c84a83f51e854f3688a93cb80ba076a861d0c30ced4f2635581e8a78f109c1ed53c588aa193a272c4e51e2d4f0e3d684f48f7f0d1421984b30f7e0c723d8c7b10f3a0c724ecc1cd13b14f062918d70a77f460c88a53bd80ba45741b553bb8a5e35c29dcc4530c9d4ede21383e6a76b073490453b38a3240b23cfc5830f3d4ec61c483ca9727186488e4b85a6de3ef23cfc3890d751dae5c98b8487fb110c1e884b3068a10cc23783fd0ed61e7a9d7d3af0c12180451453af9582180c51053ad868a0c7288bd1170ced4eae9d586090c0229a29d5cb8d0c0629429d4c13105894e9e52785db151d431e22190c6a74b0074019836aa7470d145be4b85a74614642888b84a7472e1c28a8bba8497092c9b74e1f8ca6387a673c3d119cd4dbe9b786010c06294a9d0d3a10c02180c52a53a19742182453f4b5b96b6176c2ee89c6a73f14cc519539d88de25864b087a296b72d6c2f389eca737161c0ed539980b205ea82ac52f014e41529cbcbcd09722d7a9cacae309662aca9c9c65d054d4e4628b851317c92bde57b8b16a71f09f4187538d97ca110c5e54af789722bda9c5cac9096e2ab2591c5170a262c8a9c4c6150299448e28b9122a70f14445e053858cb2)))) (q (q (ReplayFast.packedGroup 6 0x4e5c85a939c953b015c0ed81b9005e00940468d9e88ff093c94180570c2a023405481d704a6188c30c86270d262a741aa844f26ee01bc8f688e728ea11fc31f866d11ae234446e88ed10fe14443008db2953b093c94182530152075c313868b0b06015c046865306d6444419c8027066a2a72579cb5d16fe2d448bc8b64953b19ac6cf84ab0b9e0aec14b41e3a266078a3eec66d2102193a340c2eb28e511ce827905f20ce418476d900b04cb09940458411265a038c1db925083c7093c941872f049e19ac2c18f132506015c046865308e6076c313802f037206d434581e30916173a239cd6d049e4a0c33585831e2612c40e385ab00ae0d0c30a808d05c602a404f81d706d60ce419a85c90b9e182c30c81ff019a458c313817f0332067c298854d0d2633f40bb81090ed609542398ad922da0bac827905f20ce3b6c82e82630fb911ce7e58bde84ab1dac0fa86810cee18ac3b5896108e644ac5c8860117b9093e127823104aa1ac4530d2910c4d1cee32c867703ea1fdc3fa85310f3642fca1b86a5153a513c18e8af90bce26da367c6590cee120e3fa90bf09050956127823104aa0d846ed80e728d2188a12ac24f04624a4412a42dd85d630c212ac24f0462188c02b946901560d4c8eb86270d2a1a4c30a879524ee29840e38255096211fc16e8b6f16ba4c1c28b933c85bb2bdc8f88b5b2882088c91842558462015c0ed81b5038e51a4055835323ae0fbc3058d6d0686185412a847f05ba2dbc5bf8b5d16021b3c5bd42dd8c2a025432c81f50cee14c43fb87f50e761e6c85f86a503260b745ad831d15e61c7c2378603088251145b14af38d0e145c1238afb04fa272a16ed0af1e3642cc81a905b0116104403080db04e21b1a12ac23100ae076c0da81b91ada430c30583430c2a194ca1c82dd28ca0c0c1688255265a2bca12ac2d104aa419aa32d3a928b2087c67e42dd9ada0d0c30a86590cee1fdc3fa879b217e1a9417293a905ba0b442418b5b265a0c744db52778462015c6b6946901560d4c8eb90c306861854329939714c2071c0ed9277287211fc987cb5f17022df45b885170c064c3c5c15439a74e50da93bd397289a49da530d1d7011a298216ec34305ba095293bd397216a0ffc315927717be110c5fc52778cf233a43fb86030f362f7418e8bf695e727c450289ad22f6285a553c2e704462bca552c9af05ce270a4cdc2f305d6266a12ac25505d648d45538b3522f62d1212ad1f104aa14c435094371539095612a8aa4a3e349dc57b4a9da8722a72768ced11d3a47c47e350cd8e022ee45a48a1b219a2fe2a24c44d28894d260e69348a7e34d9c4da533d89663f7c6e68b7aa60f0bac57b52778cb24a043fb914105d6496414c8233263d1e8e4a9846f0c061e8c50b875526cd48d61758b1e87ff42d491a8c1d07fe2f7a91ac67916621fda85ad3f1260d2cc63cd846f0e3e180c5ee48a793f60c744f847ff817e0c123cacf7d257205ac45388e111ba239c367c51705d637321ffc60312a50b7602b808d09624ea4a2a814905ba0d4c84092b7276a41e216ec29505261934258823100ae0d0c30a80951bb6458c05f80c10a62153c291850b02b20ffc3ca82dd0ffe0a643a5922904460b5c1758b4485bb0b7436747ff839a088c50b4795a50241ac12a87f7166249dc8a08299047607347f5851913650ffe29884b128920ffc380856704462e02380c2231839159e11886790ffe1e5499e81cd28d6159c21989e4849f093c94887009487290c2f39234a15742ac89490b49dbf0e741db8edea74f122424781baa53b19bc8fa4701a8c61c0291ac5db132529165268a43951a177c4cb47d7a74e2a52380c24f2852189c358868b0c46182c02b8615011a51a4055836106a61c048eb9235038e4a7478390650fae12c49ec847f148a12d452147d785a21f5c996898325ee265a91ac62323ae29862d28d290c9218f483287a88e03182c02b83430ca651ec2d281c703b600cc0dc91d720ca50dc337864f088248d4a32944d0e0219645ad867703ea1fdc3cd8a61063a29baa32d46d28c951ee324858523ae419469e4c43988607d2a3cd38519d142061499080a7b3293454084b314d5310e12a8c42a33319bc09890950956032c1c743f3a6be0fcc6218255152218345464c43a7b228ea1f9cc431522297454686a315024dc42c0865f07e646629afca83152a2a3c9b9946b26bd48d62589234a8db1c0432c81f50ce643143fb879b14c20bac51a4a61a7be14cc2378a608e032a445468a8114d6160432f93df0e0151a6060861aa8cb2a545498435151d50de2299444a7b72a042998a769da35194768424fa8da094c1278d6d266a4dda8bcc6012615458e1b583351a79420614a8034849f44cc12750078c36188a3ebcee920e6414c840907d20321f5c1cf820f05ca274c8b189d49daf3b5c803821b1d793b5e10882131dad41e60b588308faf3ba483c904520a6419c80c806101b6022c20d8263032645e2127c65305c651b412993db049e075c05483390fad4f6e3588d370c42430e8a8800e9edf196486147d780ae0dac19a81c70c2a188c313860b0d163dbc23f87d715ee4e5c83284a50cae41c69ed8482a0cb10bc30d504382d2053c0ab813105a11f5e0e3861520ca51e4298919306063c1c168901520863b9483f905120e2418c04481930fad) (q (ReplayFast.packedGroup 6 0x511429890b707e6159e3eb930f0bce176c50a43f387e64c3c2b391f8a16f348432c87f5217e0bac353507b8ace0a62589c3d903422e1461a80b11a4a2c4c69087f7228238140be5059a1023c6a79ac16528613c6e22991aa9bdf1a7493e81788a1307242844cd585fa0f9a2f7c22305a90c9e9cb8b6b0bde0c9a0d0d195277a4a0a05ec44f017a068261acc3519a902f617580bc99ab1a4c313423fa09e3ce411f8fe296d72d6c25a84b716d617744e54c3587b214bc2968693186a187c5c293bd23291ffe3ff8290986b0f6434992830c3e2e16a3482908df7030414843d985c202c41ec86fb05162e140c946fb8d6614b437d47ab808630d237dc65305c21a7432185f30f56169a1ecc6b305c202c432983d90df61a743d5828b237d1eae170817902fa3c6c3d54be58c9606e49e646fb87b20b8405886fb05162e160eb8a9d845e097239dc19722a91bee29783d90df604540ed80330b0e0dac88a46fb8a4614bc1ec86b3016205cc3749155019606540cc83390c3e186c8ca866b00ba0dac19a84ae8dd300bc66a46b980ba44521ecc6b305c202c432983d90d3a190c2d385f3804605e40be808f1e3603e4927805b001e0ff619b8034864f4e8481640bd864e4e847f58c07017a2a02193c3fd153a1cec19340bda71a2e8c6018be5044602f22f7c4b5275640b20b8cbdf02e2302a1fece8f0a662e121ecc0b1264e4a0c29785230b4a16a42c2911106d6186c065805b288d0c9e6e58bf485db27a40f68bc684c3082c18f4193851609820b8cc1d17062ee41fe8bf8817b0f4482c40b1817a1acc32982e102e214b434e86850c8602c46a09329017a1acc32982e10a5a1a7400786430b4e015c6a081931bde0f640554193817a1acc32982e10a5a1a7430a85ee816302f4359865305c205c4296869d0c2a07dc17686b30ca60b84296869d253e174c0448685064e003c13683cf26521ba435c83ef01520d84033841305fa17cc058839303261bec363473ba6e22a74299920f0cbe372c60b4171817a05c439d852f0b52015ca334a9d94ba29dc53593db20f51d1654081cd14091cee35982e10c2a194c34e864303ee169c6b685ef801e0c64142d2490bdd05c605e82e10c2a194c0b885291a6e0a1454e417180aa02f4359861502e20a14297836b00660f4c0ed42859ada1acc17086530d3a07dc176800e82e34a7c05e86b305c21854329828502e205a434e81f70ba61a1431d864506fa0b840a493cf05a64254254819f064d0a168ca80bd0d661854142852f0e760f4e1458626850b4a7c02a86b305c20c2c329869d0d0a17cc0fb85d307a6011c85b81db046202a414593290bde003c33d82630eda0cbc2d181772442466c14280ed1e6a1d1285bc2e102ee3c6e019802f0d0a45548cd80cb1e2f4844007433f867e0f9239dc0550156039ca349174817b02f42d48f1704a6075c02a873b0a5a02f48ca91150c92161424381131e353c5e02a8f16a16729dc23b8bf4a15f4e2c25c826495872b643b5935105de2b8c2998ac2a0f71efc5265077a2620a6282dc30f04664962828c1cd1fad410e2a09164a06b0804a2c47958f2a50a27e1c42b071d2cc65218a2c8e031c0454a473b9662015439d8f17817a076c2c3911488ff11fc5354d4f8cc2353a57ac2e715e9113e9cb8f1683432bdc3b58ad9089e19640d083f3039a33d430489b2834306840e6939f14693c5e85a935f26e63e848664ed785d60c42700ce01271d2d8e3018f168907196424192808e7702f432982e30e7634dc54ec64322291cee54e85870c7a192439d80a5015202f40468ed709622d8c5308961241600d25b1c587014a46540468b629daf2a742c3873b014a02a40468ed714c200d495c88e71efa05ac95b88d1258a180428b8fbc96c72d8c2d44f1ba1f6401a76bca9d0e76161c05280bd232a02345988b6384a61ea65b1863d0c923b5c3d490650c453b5e87d938100692d8e8eb8622966302f42d44a618a46298254ec0bd2229298622d816512c229269db850a92c3148ca22850707ce059487d473b817a161488a447382c6141a227d28f15b109965548aad096a2aca127ca43130d078e2ee8a48834326e429989b6817b093c94180bd0d6229841298626817b093c9418057011a194c0d0823103c602f402b844f06d602840f181a10462093c94181c70b06023432981db004a00bc0dc81b50522188c313860b0c321a2c0668d6d0b56015c1a18615011a19ac6cf85cf08821274229826508e611fc9c8814f02123f0a23fcb1f17b611de111944088e74e5c5ef90b50f4509960bf82650cb20ffc57b847706060b44175847288ef3c6c16343ff8cb234843fa90bf0d4a0b9416386cf0e7509960bf9397216a0ffc598876f08ee414483b907b1dca099480a4477a72e0b440a793a902120b9423b8f5f164111de9cb8961271e11dc4f9444f834208c4127928300ae45720d0c24f2506015c046865303c611fc0d080bd8a5a0d841aa8ddb017a02fc06080e7089e189c01781b90d161a549bb947522aa05dc23c8d9e8343078c23f824f0b064a0c02b865303b600cc1b580a10522015c0ed803306d602840da8025038e0d0c30a808d0c46189c30586190d16033454e84410c7e173c24e849908a62d8c0d0899727b24f6c76b90b68343185432c904303423c6e0a782e502124d643524b6394da) (ReplayFast.packedGroup 6 0x2c40f186a3a1d64b4c8218cce89cb1c0469241e3817a078c9b986b107b24bbc3518c9f09c91c065c286268d472d2454a8a1b0e0209f40e68c7f26cd1396272881714861454351481797662d4c2ed88168d472fcc5b389fd0bb64ed2272ca5f151e29e432d942083c70f6405e86b125de078c9b885b7193e13922fcd1b10bed139627282eb1c02278c5098a1713f60f448c244e5968a2d045888b2b044618341e885150bf1078e1ec80bd0d624bbc35180b103c6327c69088010ee6416c69087f722824d9c4d889b3136e0f444df41e39a421fdc64d81e3188614c4a2483ff145a28e45198a3b145e180427246a3817a1ac41ec86a325de327a3d1c2eb1c0227c44f1851b114d1a8e3d183d9017a1ac405889d90d4642624ecc6590cee20043b989d91e56416e1758f6f1e8b49d41874f2b8cb219dc3fb91410d523cac7de49d98cb219dc3fb8c9b03c60ffc5188a2d068a28ba3d1c3d913b216dc351d41926e21e8c35149d9817a1ac41ec80b125de3d140f18c9f0cb219dc3fb879b16b60c748a0936f1f7a146c4ec82989e8b1ac49778c9f0cb219dc40087730fee4504842905b1e89421632c86770fee1e6c64d908507ff4ab41ff8ff2a1eb045c8b850b396022d042ef89c0a13329ac52e834514994216518831d146538060e68e008d472c7c58886a30c1241ee28d90dea0b70bac82d82989f9708cc1874f459a421fdc8a08f451e574fc428d8f2a9e8b34843fb91411fd61824795d36713652c4e2658a458a8215ca521cce90cb6438450a4817a69227923ced37126a61e8a3a2c7450f391e8e40b82eb271e229a05ed13301791e5611982d48d5318243018b0e88c7182c29886a885fb28f459a8b110d460a643049378847f088416a423d8cd647d205ec23f017a307454a8bdf1816286c301851721c102f605e823f07b24adc0588653047a4654941834306ca071c3748be503b611fc01584630f2a0bf2231ca81147a0bac915851707fe3f2a11ec0bd047e4adc1ec8c35016216dc11e85a90816071c1e78462847b08f43a286a319aa145c521423d86a60d941a1865308fe0bf42318b13079e1e7411e85170b42076c3d1802b08825114453853104fa480c55390df0c062bc22dbca450b6d118e23f84630f3a145c795860321bd3cae50b879985d638022dbca3d132e2a3454882eb0cbe160430686a51032206c40f91410f321dcc14c92d90b6d33560e689f0847b11fc589879d0a2e08f414c4b13968a2cd430182990a2e43da521c1cd114f285c1758dca847b1d548a086890ede180c11e8a1705ca4e3a3cec477180d08f6a2082eb047a3caa231cb451682180c32f85810c1a118a351c1cd13810bf623f93910f46110c8598b2a817b08fc1ec9371089e1a243a080bd16922a5450d870104fa4c8a05ec23f26e2113c3819121017a43342d440bd86720bf41ec823f26e2113c38f8819034230d40588343277a16942c2836b00b602f4a2285310d46182c3ce47d78d2a05f23cecd2502f902f69b8844f0e061e7438f876f017a2b644538a450acf0bac9c7444f889e2f2c28c8b8e889f145c28d8ba285fb0bf41f583d919aa4edc37d90fa87ff056465343fda13242121f9d46b179a146c5d2424f81260ff211fc3f3186a02c4127823f0342102494181a1232a0d940ed802b17ca1ba495c87d6847f0f641278c350162159c11f84090ace0ce4227935f288a4c3c298907a847f0fcc8b68d7b07b2093c61a80b10cf21fdc8a08c9b1e8a08fc413897502f108fe3fb914122ba326c11f81c7250d093e1f983d90ca6093c8ca92830b0606841b286e917ca076c012802b036a290ca16860b1ede0b9400783430cd6367c2e7849d07fd290e94181a1232a0d940ed802b004a2f9437487d78ca645b43cac6851625093e1f990f5049e50dc1f9879507b234843fb87d922820f3c3eb8a430d9d43ee19c9445266a33523cac3f30f2a43d629881f51487182c3114795849e50dc61a824f1e6a0f643ca916b05fa290c69481c716634a1c6904a4385fa093c1f98c3501622cc4313869521f5093e32c83f3186a02c48b6840907e60f6461a80b10c4e1dac34a80bd049e032c803424f849e16a488a86e90b0e45549cc81da849f0d0c88890f524f5078e52181e3049d45b617e933507d9416628b89f2954f1a1482c423f88a6344c69e815906060b4416d8aa7047d45769b389c29e8b28fc14d81091e8a209c0b94f459a263d140ac8a2b22630b9c16b4ff385d60b5a5b1c6a11fe526c64df89bd16c626c283dc6790fee450483d4a359462145c51a50fba76e44c479a90fb038e05f408491f8a1f7169c2c390fb022a05f2898c36b00b605f2861c5170a322c125bec0bb05212cc61f385851ad10fce1ec86fb186a02c432983f316fa4654941835306ca1ba45f281db004a00ac598840896fb0fcc61a80b116fa102284dc16519a52df684d90c30cee19e432d8b7d0bce2852861c3d90df60bf41f68795170a0fcc61a80b10fee450486190cd838e0a6284dc3d90df60bf41f68795170a0fcc61a80b12186071c8665099a1321a8484d50cd9a421fdc8a08d2502da042414f50c3812634a40b28d2502f12cc61f692111627114c6cf47d796620a640e689bf137a088c2fe43f387b21bec8d28c350162068466a8b8516260ce469283f2862b0c5469043f382f205f407c810922aa))) (q (ReplayFast.packedGroup 6 0x5ac9e488dc91170b9c15348659116250c32d943d23fa1f1c4458943287a253c47e893f1e1a21944a3853120d63a3c305905705d622d24a3c16b11ba01bc0358f0e92571acc145913691fb222ca1e89430cb619d43fa90bf0fb205ac46e806f00d241bc47e894f12860324037806d00d6251c30d85810c1a4c3430085f5207214c41e892151a0e114c495488b9116178c72d488b80de01b42e6860b129e43141728c7f21c6222a63fc06f00da01ac33683390c960b1a621c35d232930fe6e4822e986b17141004bf388263d2a17bc0a905ed2ece2ff942296d71aac3134b638bfe468a5adc19f1cad026e06a809a96931ab46c4481381a6204a272c51d09c92bd62918f3495e7147c6bf47e3810e1f8a004c06300112bbe1d5803d00e92b667a5839f21fa1f0c008800319612b0e1c48a43899e0f2a144c289019928e628a8702945b016c1b549d98c36187a40ac815232d26de29991389367027c85349b180ae016c0b9440b811a024c20548a7811e024c2854817a1024a720b0d09502c2041a3d8c38d0f53186435d47a381ca02aa1aac58506aa445217ec2fd160e146c58a479d8a26146c47d45c38a264c2a24bd1c10da5120e2e1864e87bf0b84659424b8fee092c9d543d9833e0c1219cc66d0b9d0ade857939484ab3fa45b18ff482e3470c18240b1a26602c205ec58703ae1692058c0bd05c602c41ef928303ae2a741ef919502e20d4c29780bd07b202c48a392830db2075c0ec82e30ca6024c15b81f70d3a095403789b7221d0ade94181d703b20b8c16881790cda47b401a908128b6041491391d31c3d05c61ef9195017a4a0c0ec836b066a0ce40eb82e307b202c43298171045e097436c89d903ee1a7412ac61d25cd05c61ef8583232a02f494181d906d60cd4013802d067244440eb81c706860b8c11883d90162194c346850f0a4614a454e86d909063c2427d93311cb20aec15b860b288605340aa8109096234f4298825502e22b6417590611dbe2bca241c2d10cda4cc415685ce87bf02c405e848303ae0b8c54e80b1092e14bc206849701620f6405e84831b8e1b640eb81d9038e0f7c13b852f256e0b8c11894571af6093c22b8816892f02c405e82e3237a0f7c05e82e304620f6405886530f621e8c2d481d903ae1b646e38497222a192c2c292b70f3a51643d487e914c200d23d4c44f0f5205c23d1c7b107be02f411883d90162143c2918529114e1b646e38171222a1ea42c2864b03ae1e8c81a48a78b521ec613b83df017a0b8c11883d9016226c40e381d90db2371c1b58339066a1ec440bc9d9288642cc14c91410ede0c3c17282eb05ce515457747b187be02f417186531362371c36c92b703ae44440ec824f017234dc22783d9067208c405886930a4605c43d891630f530b4418187a88f63419430f47a99586205a3a3caf51691120e17188a687bf02f417180b11362075c54e84830a5e02c420680b107b202f424189b10ca60b8c1ef81d906a61d1a1efc52f09960f7a3a3cdc70db2071c29782e304621d1ca2b8d7b28862dac0bc821f28aa4e14a19474785a205e43ce8747011e01bc84047478f3a19344ec44978d6234dc65981791bde1a14087873b01960f6c0074483890602f417180b10ca6125c35884cb0ae615246f7449781620f6405e848305c6229c0eb81d9038e08c424b91150c9618f42c287a904ba1b646e3879d22960c0c40b87470fd2298401a92b905d64ad23a3c7b105d61d1a3cec2d10f3a05e23d4c091251a443401a8a610f51125e1ec80b1017a120c19c82e3114e075c0ec82310ca60d0c88885a106d635a419a81c504ba1b646e380b913b2510c5b589b302f2087ca2a9385052e322c2479445092e1dac084927a93b30b443378131095605240be49b788a600d40b2810f0256478408349b38db2371c83f8ee51e7a084c80a448387b214a429186931362071c3d88747227e1b3c5b58482902f205c83349b1817a0b8c05888a7a8ee11fa40bcf3920163b6c1098c3e892f125c0a647b1a72e485c3fb86770cf24cec32d944d27462d6a3d1c5290a46192432591990292371c0b9879d843e4ea23a3caf716611d1633793c48ddb043c3a3447f845e097a1ffc7b123ed078e0ed81b528b102f60f19195017a4a0c02e8c350162194c37481db17ca009401589b10be6229a05ec1e3232a4a0c2c180bd186a0f6402e81c70962076c0da8d5315ee4e5c376930708fe4f641ff84b30e891bb657b9397285a1964305907087bf1ac469b868507be15ba351cf7d02d612d446e45b78446090a272c5411a25078e0f186b1017a12c461a8578864f3f9479f823920890bf628985151609078e05e84b1186a078c19382fd272d0c9e0f180bd096230d417e83d9016230d405e81e3064e2bdc98393d907fe1d142598cd508fd0ffe70089d2864f12c419382fd86c2320a0f1c0bd03c644cc9cb41e383c60f6405e84b109ca0bf42db83ff0f4513960f183d9017a12c4058832707ff045c471432795ee2dac94087f719360ffa0f1c1e307b21a5427241e387b202f461a81e309621bb419386491a090c9e2d286e922aa032c8d2900683c72bdc3b583270f3a16da05ecc3507b202c405e86b10d46078c941919500ba194c05e8c3501624ef437481db17ca0094015881713631a3c453c44b1b3d205e2f98d3683c702f43588c3507b2) (q (ReplayFast.packedGroup 6 0x189a22fc4b1106e1a5c32986910ca2117c25b84b30af22ffa22fc4b1106e117c08486970ca618d431886990ca218dc2b78b77124212ac252811d033a04c42d685c90c5f10bc48d817d01ca0f2a2d6c6510ca62ba4606820503da198c6c782ab0b5a18ba490c6510ca612c434b863707123034a0e8bff12424bd41028ae903da36642ad85591f692486328865312b6255c25089198d2e1a649be8691193e0664877456f896220dc08486970d3212d42ee89190ade1284490817d0c2a053a490c4b10bba194c328865507123b7c009456f89621a5c32986910ca2195449083890ade004a490c6970ca61a442b98b68923312c434b86530d2224642bc8b68923318dc31884b1094a2464255491b80d6042434b869926fe033248cc19d00d61a5c3298691079615e44a0807f21dd20de32986350c621a4432886550c6e20dc490891b17a624642ee85e7179e2d647728f08924318d431886910ca2195431b85d90bc617945eb8921124a3cac5ae48378ca618d431886910ca2195431b883713d620e44f885e10baa271c4f68f2b87123c2625585c9094a067421780cd0c4e03a41e54ee58ca619545ac8389179d3b7e34b86910af10b6e11182da9db307449474ebf8cc64f42754d0191eea0a8c8334e6985ce42e4187822125bd396e084829b09624aea72bc1d30b3535666ac8fcc984300746104ccf999e35326f8c3890b9137be0e8859a9b6714ac1b08480902f205c01a488385e619742ee8db311064a026e4c453067d36ce0f682a69b4f369c76c8ea89b4f369c107820b1fc1369e7e882152011367e1b884d306d9362610b82091d7d332e0da8cca9aff112c6bdc66f026212aa697c6550d0a147c34e4d1d8a6649aa683c0ef03064dea3d1c04b0f45341678b8337001d33562258d2e999f016c2404cb185e60b5207ec0f901fa141a64fc6990d2e05da5a1d05d0b66402a005c5b300152a8e5a182f31545322e0da82bd03fd001621080049907034403b46ad8d5a3f94829820920311ab63568217041a400a356cfdb04223f1a26ac6ad09aa44922dacc7f205e42742da90b098ff31fc81385af206131fe2d985b1213d31760e881cd144d30b6027936895e7456c0664a41807601d23a4c71b0e9106fe1028201056a06fa4bec2e102f125ae2138501239d254678584ef1e091c9e36b87270975253e01b80749293006c018836c8e5b1cb43734947809e44540f0428181c230b20dec1bd03fd004e5fd8bcf096a3032005c00b06f60034009828092870e6c62e493f8682142c28385a7124f0cdc9db406580c601941554909826205522cdd21f0c52166a0d0c1a11311240e20884388343068452e85dd0bc6179c52c8a57148224061c4866b0b0646544809282834326249f093c9034124061af924d0b9d068652085df0bca29640d08a56899b199c26648fd8b120e2c2e743418c92141c2858341276d23766f886a691a31a149e048cd884e0f92463c64d0c8212a245ac457095522b6164819a91470b7c1459410913f017412748938b6a16c4839488d8cc2223489c488fa5aa3044442c6051769220620c806701160624a0d929a824f01840934497807203c406c815f092e01d243dc191112d21ae209832c90c310641998378907f156c0c38f368caf11ac1a745618a3e369a0d2c1850349036e28b92dc8193199c41e80db0cae12d40648561226622b22b0c83d01b6195c25a84b10c7a19bc6d8853110c221ac17787a7103e1dcc41f8561062121ae8998884907f0bbc90193dd1d1e483410b81c70b2a169441f4861a266249a32bc0db0962032441e806b00d2195c430855b029e25f4084866f113e1e9c897829a90c3032432b897d10c214c4337889f0f4e47fc76b40db8192036c32b9223018e2184247866f113e25f418382ef05a2418a430c8fd1b61195e33388c681b7032432b80db0a6201bc0358f0f2569195e06d883d02d6195c298806f00d62184787888e8caf148c32b86770fee326c06d85310c7e141c0ac91310a6205ac337806f00d63c3c43f486180de01ac78788f281b7032433780db10f6364c46640db8cde031c06483070cd6195c06d82e705d6228a06dc67710021dcc3fa875702d601a484988f3114625ac267939305523bcc43081ed01de0c4406d8c2888f701b40359028834b03640d2923b00e9032645a847b0cce20f406480c7256e13041ab8db11cd224242a781090a322bcc1ae89570c0a44aa23dc8b50cd619bc31f883d0192031c0b5847b1126238426083571b62240c2a7851915e6147c1ae89510c0a36ca23dc63f116a195c23d886b1eaa14ac084848109622182435c8b508f605ac435883d11a21464440885d11af1acc1e9488f8a66235a440c16b0c7a18249a7911511bd11ee43586670c6211ec013801701620db223dc34302d6008c1b0852b11be11ec303927110b921ae41e866f0192031c26083571b6239a42a7810915e60d0c1ae888110d624047b192d090d7147c318863f004614649678db30c1249c4435488191024b3c44745698a2e12d42b448b58192031c45a8db111ba153a45ac667116a23f626792b6916b195c25886770fee05ac333866b116a237447e84cf11aa02c422193eb11bd23f60b584cf11ad237617086310046148c68e48b582d6133c4704865a2821bf438f850f26d9036e06d80d9062520f641e88651292) (ReplayFast.packedGroup 6 0x11f41b743d7812639ac199808f1cbe107c277808d1c9216ac26c83dd07ae0fbc1fc84d512a2399a26cc41f252a1e2226ac665012639ac0468e49005a00641f783f91cce0db426c837085eb16ac3198093011a020c048808f1b564f9c1a684d509b6331c29f8e491cc239c4735826d083e0ccc736806701ae0bd226dd3e7069a1354062802d1e2e030c049808d0032024404787291c621f2c7268ecb09b60724349852103d20dc46f78ecc89b702440498ecb011a3934016801909b60dbc4698ec68f971ca47188093011a00b400c808f05a6392c74187cb09b60dbc73f88d3880e3c0c46947cb811e024c39480c50186148c0e44729818a030c94c854e8a7f4f9c1a684d50122023c29f8e8705a63b3a29fc0930122023c29f8e8305a63b2a29fc5ab011a023c29f8dc305a6392a29fc7cb0f021ca487e841f031e02440478e7909de1bbc179853e9b8716ac3e591fb083e063c0338083011e09b46e1920101ae3a1226ac5ab0126023c7778e7d09aa39946e18ef489ab024c777808d1ca2199401680191bea136c26a836f1e063bac20388d387f2234a6fac0931dde023472880c5005a3c5c0618019011e07242a786930a4238c40f483711de237be78183f511a5370e0c480f509de1f2c92f877c9b3f006401581e10122023c17588bd105e07446cf4dab92b60064048802b011e214c0f081d11d3e367e73a82d31d3134e61778eda99c724944ad8093005a0064486837106960f4477e463399c634e43194d8f85a63bb2319c63312e5362e061918c8c67024c782895b0c6645341e3890d12a223c41a38efa9a7319944b3808d003202440158d390cfe07847518c55011a394c0488ec904722df441582171da934e66fa80911d92023c74080c305a63972671cd391b16338c2ec85d7279220ca671c0190056338c4214d8b92b6351e2ec885292a300b400c890d06e20f447188938878f00b400c914d0796367c1e3463392b618cc06280c3012600b400c808f12a207242a785211c6224341b8892506963bea4a8c08f1d02024c4a89167127134e642380190056338e1008eb5041a078475143618a560d847f68d408f9f2d8c67187ce92db1a1c393c5e31bdd16e632985b88cc71a5c34884cb0af10f1662f83c51c65117e1e78bb2884b0ec41db83a51c06363c70943c5873e386a1bac02b012200640468e290e210aae1c284aa834b18142cd412381de048a0abc4a10789042e209837e81ff197490f409f855611ac25881091dca053c0ab845f0d2e194c34c86510caa042c39382d1069a0c2c0be8c9f0cc603fc2128d91013e02940d284a106ea0cd41b843758ca6358c7048d391892094c0f081871b8606d418f820f1b15069603584b10ca618c434c86910c6e12940d28d631a7231246ff929f04a6078406c8dab064a370c0da83a304c631846c583751c1d069618586530caa0dc41b48033072207844b681a4884b194c0ee8d7881ff12c40a78c9f032a03fc34c834d0ca2055c168806b0c621a4431b9261064a10946a384a5223a152c8aa4d478942351a212c6970c6218dc14491550a96141421284a49a8f194c6a387d5a6aa4ce453d466381fe1a5c34885730cc6150439d4727821212c477286cd8262053a331c6910d3219441688325025e0d3403586970ae6151c88e45b984a607720d2cc331a4606946af4375841e0012155c4b102123b940a7845f055604c432a89a10ca62b2c0e8865115a22b4c94087f70f8e4a2c56742ab89620424772814f05560dd408e86370c6212c425285310ca219541508bdf0cc622321bac4b102123b940a782a10ca2055c168845f023a197433a87f70fea45043ab82a905ca0a6445183750ca61954717898a86eb194c32a932085571c9c25881091dca053c035811d02ae117c32986990d22194432a83751e1204bc09882d1069a38fc5e58bc515921974155838d1bee0aa4172911e85572f1c176857d0b720aac36687d49c7f352c2ad8e3e9e1312c40848ee50942053a393c4b102123b940a786910d2e15cc2a884a11dca117c6a58c5f1c3600e406c83a30e4e01d2772c45f1a96379c09f8cf11c6622640c18edfa3c61c641404e578c6218dc2554e2f83a22992224c6071cad005619884490029363e02e884e9a8f12c46a38d8f1a7d366639a871c9b1f156c2b28e2e972710041b84aef81ba2bba4b2c6970d2215242b949578bfe4c524a0cbd31fce2ffa48cc4b7123124865b48fe716b1246e348861f0c5e18c431b90ef019a10b4252491989722f12427c6530caa201241bc0cb0d2243ba331c6510caa2b441798bde8c5f18c431b922e8b5b1a4430f856f885a0f2a22fc4b1106e117c2b784b7096a1a5c34885790ca6272c4ff85ad27ed15be22f84b10212194c3288853141a213c2b78a130bae274c48c862f0c621a4431b80c1070a43bc252462f8ca2213c429869107d2189a2b7c6510962213c42981090ade16b608486970c6a18c434c8637071212ac25285c9025e18ba22fc4b108be17642f185e50b5a042431886910ca218dc30f86270cc625a44b2891907d20e1421784a487d31a5c34c83e88cc71a4430f86351e262b0c30c807f0cc524663188637025e246425446638c6a18c431b83890956173c098812f15e516b6084865111da23c45bd856f8d2e1a64348865102fa18540ab814f026204bc168861f1726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2434492894d005a0064478836b212d0e864b9894d1302249449c8533088645f4869890c872f00840168029003200ac1cb93c923b90e5e33284d1224a1a4c34a8e3684bb09b48ef41b3a53206cc43a9101229a24344b9822304ba24e41e888cb0186024c0488981060a0bac823425d811e13920d9d14d121a25cc04787f909ca260446586011272145417581b284b71ac44ec41b3811a024486e90df04ee071c12d416789ba0f2a010c16703660e8412e839710ce0424416882f0042030c06280bb15e60a6c3a590bf0eae215c94b91130c1616c42e68846872f0e5c3948093011e0f24291850a8793114c39443978126023c8b3825d0042030c06280bb15e6084c1cb83070126024404783c91f123ffc7fe84ef11660b9c44443c984ba008406180c501762bcc1098397069a023c1838cc700c2024c046808307923e447c78f271f1a106c1d280d104da1afa1e4c25d01860c1c1098021018a02ec579809305a6407c80e84ef074a4f2446c439781860c1c048808f2002408c1698f9284bb19fc820421b8426086c10c8fc4836709743fc816710a625cc10c821b036509760b388530432086c465829922821dbc60c8980836721d40c4c6030b6e439c39e4167805606cc0c4820116d6214c0b383c90d5a023400c809100561fec0ed416782ce06cc0c48b6b12d2214c2ef88f112e600ac100865301220e5c12e906f0446084448688750b4612ca10ec223126506260c4821d074319a49f4421d89aa214c13b81b3043a232c1d089690056080404784d9201e3e6410682d31861136606285af0b66186c80d44d590a606cc10e816701760a444b485df11e225cc01582010ca6024c1e480b920de2434259c601011a02441718d37220a097c22783d7838e437a1e4c08d011e200a1d0c1b312d200ac100808d0122023c1cb88031ff616cc81f421d92e606243fc887504460b2443a88530032024401581db20a106ce0b39283038e06242c18339036609dc0f383a110a6087490b872a8743396430e93e48367023404892830ff638aa0c4c167031206cc1d08f7b0ca603140618021017600640408af3243a47a42e6866512e6243443390412506187430081090522094434e850f22550e8682080c50186008405d830115e647a433288a105a2232c69c8980872f3b242d98eac836706241cb80c50ff206cc35589d883670b440d943978176410414841b381860c0401582031142232c4b482e7168506260d9818884bb3b542d98eae8367030c82083008313024c04680830122023c12e81b3074220a4450897311960d341cb82e71cfa3b147288eef1da63994112822301aa10640c480f5110214ec1e8870f02bd0e860b380c5050e186c3558620872f02440478ec91b1e3a02143c5830cca173c27d928283670e8412e81b31195097604680910e220b7c12e41b391420b9c4338145028e07ac8318fb91299059e0d982870742256c6a389691142031406180210176024c046808f15e6214c2e6860b130225cc33085ff0afe0c2482088cb069a219c1759297028a20640b3905d20163e5c79c87c7041a13c41cb859c874302ec00c93c901010a1e0d982870cd202ec00c808109c244f2143c95b00320244015885312e60a1c1d088cb0ff20b240ef8875039e0f1e1118fd68743030c1858304850f25cc429895b011a024414388cb1c320e8412d887504fa073c1118fd4874302ec046802b05220b8c23f428792b61fe443a8607219e22b413b85b70e7a448414e810910cd06ce14381b301860e844b4896f0cfe0c1445f82eb003200ac100884703c23acc1068e9e87430a1c0d986330b660e842ec8853018600ac33f83050402215c6cf8eb28743030c015895b12be19fc18288bd05d6080475942f59d363a5a143c1b3050e18ca151c0c50c350a1e015820301860c24143889d12c625ec2d982f31d650a1e1a6802b04060314048861b050e0a8c17a85b3112a0bcc4b742f59d5a17c476042a39d8a17c477c42878056080c0498eef1cd63adc63f82a3112906ce06182f5036619b418441b3850e0e840d9811d23ce173c17a8d8b12ce0a1c1d0895b130224e442985e511e20f1c4a685331dcd0a1e049808f22ce0bd41e482871c621a1406280c30126023c0e485210186024418483050cfe1fe44ad8925121a25cc43a834b04463b1a1e4c093011e1474285863f0c92173c6c583c70d6219f44ad88530bca23c2143ce31012600b400c808f28020dc20d9c5ab0c6606cc1e4828707410e5e1998419072e0fe4932837a850f38c427180931cd60ccc20c808d1c9200b400c808f08a60e04669877d06e20a1c7318e6687430f2431980c5018600b400c854f0e5219ac1eb83a1098e0dbc78188f0874345341d043d7889612fc25543c9818a030c016866b093612441eb854f0e5224e4259914d074212044608d4c874324944ad8633005a00641b8890d07920d2c47883a11e0112ce293852519c625ca1ebc093011a00b400c808f1c621ccc2728cd30d260dc489283c9124a253448688f109663d0a0d9c2f50126024404781b31cf23b2c7308ecf09de13520d9c3d705ea030c0d9830901260ac477041b385ea18cc0d984d581860c24049808f0cda0ac415e83390c9214344b3893883670ccc20c85ab0186023c1c0878323120c2415082bd036639dc2778ebc87af18cc1eb8e7087bb) (ReplayFast.packedGroup 6 0x1ebc21c8c8f09df103c0cc8616892f1d3463940058242194c32a82531ac6015c00283c5866e2e4a002c12104a6358c02b824d1aaa022469180610d2e194c32a86371ad610441e28075000600e46508169015233ec28582d306d21e141b881811abe507419a80050e261bcc0af826f09de35f40fd8d74800b359c95187311bfa1ebc2d58d75040207ec00243c588221b4436d91b90e621ebc72a84391aea35cc1f7848d0f0a359c6fe8d790b5616cc1008d5082430a2c1188343007a0f1441482531ade0eac03a92390db61e44090882b1ad504861298d6f0e621ebc6ba842702423a241ed412189c6140467d818100ea125c36886d71942048438d828102be35cc07a813d199120a6118828b078a00f41a186970d3210344128c8918e60eac124873d00ea1b6c39887af191e20a4217882b190a0f94280817890570fc44814829992a105c9db843907e23212412c231074a1d321e2c03d1a4634fc39783ab18de32641e286e0800b35e46be8d671aa209cc10980048f0b194c32a801d0f09185e3298699051a489c30b808d1c3920264e384b51395200e61a861e8ff719447b447f981ba31c23e8c09f19591f2e04f8ca48f3b19441688dd50b6636123c4c4cf01011e0e32882d118811d0638d8808878b48e403a43ad9a3610e21d2c28d07220f143c183ad1c66380c70983a5043a314a212cdeb1b8e097a1d6c789075a1e0c1e283910d32314c70184250e661d0412f47898f060e4434c8e0d109e1ccc00e805d08fd1e0e1e28783076238ca3c1c3c5075a314a3a1c65105a2379a39ec033003e38a2395ccbb02490eb61e28391051a02040288e03078a38cc1d68e2d029637721e2c3c507520e9c1d58e3d18be052c6f343c587221cac30a83c50e6638341db8c488e67015c42743c5878a0e741db8c4c8e570e4434b86530d32195439983690e56102412f83370e7a0dba3a0c84f0e7b007411747339c1a0edc1d98c491c0e052c6e9472b8d2e194c32a836900ba1024394c33706dd1ab66d1800900220de2319c6331fca40641058ee88c6718cc109820d1d3918ce7e382191d61168e996945c8a7f2f940ee4537944a074c56e44f1841a084c75544eb9f4e084c74543c78432083474642f58a9e12cc066421b9b4e0f1c10d82f489b7080416344d595a60b9c59043c9930a26ea1e3cda7042e08641068eae874319a49f1431b81d20876028808082b73c541d290a280430f1c0ad823109e214fc00c802b0042135445f402181760f1c0ad823105220084278853f043a0c6c2f3827d0742136c47481b3079225ec17590dc89b7024c048860304461a2481d874107a216dc97285368637030c0498091011e2134301822310ae0c1417590471f2a13ac277920c82b70084278853f078e0874271867102b62134423882b105e4a0c0e388570cb20baca2082990e9642fc05882e31c2a1a940d984dd0bd2437a0adc0210bce14fc278821d02b60c6c300853709b6168a29bc8e50366241226dd283038e0a643aa88010ce202c41718e15220a06cc70b8d2112210c6e1d0808d011e23a44b19283232a071c1a1835d0532247c3a984430f0e329c23a415b89e208741d0853f02b605744b1415b843a0e841e3853f09e2030c182815b12de05761eb928282b7087401085e70742201c91487ad0e3e20641e3853f09e2196429b84db02b61ab4221815d10b618cc1e882e31c2a464445c415d804208741d0815d0e3e20643b7809301060bac86e8ed7228a084413d831b09de3ddc82f901f05660d32356c71f10321fdc3b7872905d6437476b8d21228a09fc2ad84bb1b32069a26dc4db0d5a1ca645f88a9188622c2356c093011e0bac48e86a50be23e7226dd0c719ba18cc175891d0be21a921e3c7f909e21c44164853f0032024401581db2506136c4238963039a0f1a29fc0210bba13c4426821d0bb620cc0d9883507a218041d088070e9e2ea442b44f1804214fc2f186ad105608741d08729269d0e86271808d011e144c28883a1022e05ca1d0c4f107411ca62ff860710e11ab600c802b03c2136229fc019012200ac0f089550a7e1fe443690cf0e22088c1648fd68a7f22f442180190056078429f8e0109b221b22c8c59121a118ce45588bf243a22a22d1c1a1243a217a29fc02105d6215c2f1895e843b024c04785a310ce18cc0848021043a071c14f87530f0e14fc70c91951262177441d453f922604240168343224624b48a68529283a28b210ec86702121ab414f80210a7e1d2c91487510efe081c356808f09b2218c41280210126024494185a512660874498857b0c063e1c7d4824504863f642ee85f705aa062c3e880d304ea33643a146ad90ce18cc26c88631226042401081d30d5a24bc3a992830b521e1c49883432246176c49688d90d7f14a4a0e46ad9c0a219a319c11710cd168e29187328a7f24bc2f1883a8a13114489390b889e3453448b44d389a6354a26ec4dd11fe144447d44dd8a2a146449644db804220ac2f185dd10da4a0c43744d9811a024462a44d583b64a0a1e4c9071e5e06821d0c79d1226145447c439786ba3cb2010d133004106ce049808d06b2101a010c3970366024c04783a1004214c48b34021872e25cc01081b3074212cc29083c889671a1406280c30126023c28443c9929a26044928517121a18048b5848d07920e2498989688793)) (q (ReplayFast.packedGroup 6 0xa2c328800b05420b446568231009631ec002878300f2335c0a0809f0ff501e640980718dc2478c44c404b8516194400582a105a232b40028783051a012c04f87890ff5002e002828b0462002c036807902761e0c6298c2701c2060c038814d18460abc66180ef188a307c1268c3b04ba0b4c20784151856185c0cc8c5a80e30a2c002813b00f2309c629878300e2002c03686310c721a64348828d02920b040ea8249084a08040cb8033081e133c1c7424983fa200a0eac6310c7201e4145800502761e0c03881490582309c629800b00da1a641468c4d0826065c21281fd03aa016465a41d580160a2c002813b0f061a6421281fd08fd065e0c180e1011a09340b48c3b1856022407a86ef23be478c137871918c6069c630855d18b504ee038814700e21a5c34c828d11361e2203cc071000a05040cb407180e204ec03c81390fa237820d8c3870f5101e6038813b00160a340a8804d004a13640d8824d02d201e46d286111a1101e6348863703aa081430f806d00f1075634886310c6e187c2e284aa8363009434c929304bd04ee09d815480e3002c00286310d321a44328863705160b4415982af00e2053c62281b1084a07f440184aa8363093461d816905a630aa038c14500160a2c32882d1056601c464b8183197232dc76f812480e30514328828b00160b4415782b300da08c404f8ceb00e237cc0c180ef008a093430a87071b6a0e4439882d31a3238b407087af04ba13bc71c40258ca61dea005c005001630dc0128d971b0a05143e5402582963612005c00b004a04ea0cbc143188104ee145800502621e0a012c00b027204fc656800b028204fc04f8de0801708c4005813b004a065c0a58cd71986051c0a58cac832f052c63d4025804a395a09dc025001600143188639051608c43c18c27189a307c161818301a6330c611814918ae0494383873118a6049e2098565073610f2012c00b000a1a5c31886390d321944146828b046201bc01282d1058e049c6138c1f1986308c71b81490d2218dc03c861e824f18e4318828b0ca2002c01282d1058e05140a5823100e2027c348806f0c6e0a3430f8cbd004201e663092f480e332346758cc31971009600286970c6218e4146828b04620b0c3c18c7b19ae330c656804d028e02046f0941d077a37742068dd30aca0fec55d400b800a1a5c31886390516094c005802505861e0c3a18d5b0c2a0efc106941d1bc226942b28ddc804b18e431886910ca20a2c16882c70c3e0014129802500de09342168617032e01c46138c3b18be30ac106880c80e3051464f4025986618541df81451ae6027c650400b874a094c12680050c6218dc1458071004a002c10682a51865002e03c8c271876314c626818304d60384209800a80f318c431b82a4804b317c6dd8cf11c66386c0a2808904d6060c0708413004a32f2038c6310c6a173c31c82c30e861e746ad820d1351009607791de800b01c406c849705161944168802505620abc1508249049a00141d28a410da247648e2807903e602cc105860f024a334203ccccd008a1bbc652816919fd01c624b828b0ca20b4401282af054209241268005007634ac693820b0c1e47143688712804b0a2c328849705a20a84002803b00e2050c0a480251a6a3274662818f01de047c87e86d7074a352c10c8078804b04ec24b8651051601c40a186cd19b609b40c280d9000a06c404486390c620b44163806d049200ec11883a519e2290410c86d3024e1c8420782d303aa185c66085970332337c676802508363392366c0d9000a0a2c328849705a20a840c1873c82770a2c328849705a201c40a18149054209241268005007633446548d2b008a036439940718516194424b82d1054209241268005007601c4366813b029e05a43a686f3043236ea3a6c24900e219441458497000a093416886cd0276053c0b4878501b21d323c2cd3505a633da3a6c24900e219441458497000a093416886cd0276053c0b482a100761d3466d8d0d0fda08646fc474d849201c40a781690e9a0b4c660474d830a00141458651092e0b44150873d80760494399d0fd0dae0e9403a413b854204ec1598c9d195232bc65280d904da07ca366c28b0ca2125c168807102121b3212ec08904b918461698dce892f001424b8d3101b20014124824d1b4a06c4046803b051a09dc11880730da61b6c390873103aa1ccc39e810902d234241698181063e1844187473d807634c406c80730db61cc4038814d00d6327c0ca874d0e7a374a3a6c6530d2219541b483911bba1ebc8778de28e670fbc39e8dd3004a37646ee841108720e441cf87331ba91cf62cb8de68e270e9403c46f39a06334469580d90fd90926002803b05160e9412480dd00ea1b448ec882518f6194416886f30542319c389814318de011463447138de6319c04f8c8c8de7194416882a1027631a463786838306049224bc2191bcd0f1621483e68493209464441218d22187a012c0570ca619541e240058516001406c80d11a461cbc6374005874a04843298655051608c40028d6f1c061cbc124805d19121cf49218682800b04841188005092e00943a68c80804b092439e86530caa08c402e837107de00943418c6e804b194c02e81e1036a009412486530caa1cf41b883ef0d2e1a6411881790e9a31dc3798791247201ec1098c928de7) (q (ReplayFast.packedGroup 6 0x190432585ca99134ff454386031821321e34a928304a2189a642cdb30c9235023dfc5330f7d209632f85330d4d0b6611082d88f830b9c3e091308903112c41284c515e6044419a84809907196c2ee867499030bac0f24c7f8a6642da417c429105d31f61688150862327cc50d84b713a9079618881e5250131c6638911498f7192c8f24c7798ee178c2f38afc98ef4d0c4dd4c719a2e07642d44c6f817a4efa631cc630e3131a633882d098cf01bc1e592b498c7478c43e4c5b9e7639ba522c4bf148931360838c50989326d40e88b18988b192c14a93be987f2f142ff8bc898772c6c3068b1c83e307c46904c378a62424a138c27104da3fea61ac0c9243110160e39024874b0e942024c2b8c8218e4323864d187d308e17991388223044408c80348e4b060439245758c0a15d2385c66b0e15226e01e889a8e7b038439e4be583064b0a093c0e1024d16de30185b69753178c76c4215842a3622347c02f0d1d26ce17089b2841f083c6e24b938832496a03bc3b700ed184620986108b1319ac2c44965899625924a7c0d1129d05d61458174960700dc6414af3898a35fa47ec66b11f92b662608d64954706548c04aa18c8618ec6f842c5885e0b12530c6051d211a3e00d8a608be71a3c2f94a998c064f4a520c5ff1f3528763038f228f7f145c3df497b8d0a3c6a0c9c2df03251c8e293872292df148ca3049698aa24f7a4b3c5e125791cbe02c913a8e4b034c0d3421984a61cba03bc03b043201da31fc50121e5170e31f8e9289e714641a584b51ab10fde39285c30f160fdc27949638a32257e302871e92ab13cc1e7807892a308046e39476929b1acc147862692670a2c9528192925f081c123492d85c21acc697492585c635c2424c2e110910dce171837291ff1ad447f44f5888638ec27a891f82124fba48bc66b07124aa22bac51b261113ae25b93ac883f056427243818caa13aa0f8c1e51dad049635885270ae901ce068803700e61b448ec91b9010a01840c8841f0df245dc008812503e20e02489c66b095524462ff8607147520560c381851029241e32886671b92193a1eec05b07b9240e34291f291ff14a42bc48fb882e467a47cc30320c520d632e928883c704c48af88352102078a474c1d121bd2396a2a875d0401236638f920d1f7a1dbc2ad831091a73a3c2a9855723911cb6021834f0e5a0262460c1d3242d22fe1758fbd1a42424c40085570ee63b5a459c129058d22c688e86b30f511f263e482d087b310bc458819f11660f6417088bf011e504c1648308917f067c45883d906123d8403686390592516245ec41315b122e60c181a6916725f418248b18a4614a40fd45358c960a5414993be886312e42188535263922b61ac85a89157175432d921e9153027c8c981351b791e96213882e897712ec3d289dc913b00bc01993a51a520dba3d2cdd709760d144e6477580b6312a25dce731bad02be25d87a50eea46e438c8379016a02bc0d347e785ce0bcc58143f787e20fdc3f3489b875e225641f923b0d012226140918f153122060bc805302ed219e2fb8e2505a9218e30286011825217e4ea885b8bc62de242bcf170c9d1c2e267870a909f2e643048a76909b10a48e845458a8a025a423c4b519e913c635890c889d71ac46c043c7878e40e47fc820b1e410f1e2788ec104323f4a106c847041a13ac1e3855d1d490f1e7e782131d4d08361e38219041a3af42ae8eb8908f211c7d88ff70aba3fc2423c847109a082c7db855d206d213674a855d1e3d211e8f7903290870d2c2e8483b85c605da2c4c5890716172241ac059009e054a419c5ff0bc64f5a417c33707d920b635a8e1090573c6478e86a11de50b4e0ac82d30a160f3c8c24829889636ca412c4c51a9920361118cb09007497417981591a66424a3f8c3431d111fb6a058c008faf4e449c38bca8fa3393c148472f81ce0154055852f1c9e1cba3e5c40126c51ea617083248f3b1a4c3eb478981c231f23c2c1b51b8e07749e59194880f101c887852108191e0e02b824e8a7b157429e45f1807a0eac03b42278be2089a3a6c39f00ed1d1e692861f0d2605f239ec41303060e6c39e800d0d591cf61cd8183001115b6185856c8e670fb41f385210a0d171e2df85c70c9d120e2de84828e431cc42494597830e165a389c41704ea4802379c54122a91b3621b83ef095a14e627185388d03036403a46178b560dfa004c00906f118461c98c588c1f038434181270e621c1a196c4130f2247ec196437b86660dea2cbc415190d13be03480e90199125e0c282670de101de06e80768927038c21e426f88420dfa113c26f044d11ce045841124a110fe2809154884b181c3028a5e881f0bac59e440595d60b9c59f43a585d60bcc55042c185d62a8a158c4930916193a152c2a5143a0bcc51f42a585d60b9c515426b8d021d1a12fc45115d50936175944f096a09261798a9e83ab2a5454184b514d9065e2a68096827704dc04fc66f0951025e291847280f314bc202404b81be1fc2005c0d707ea10441d68096800b00140058c2f0096002c03c814b193a027c6a14079801634c2025c00b028a34c2005c0050ca20a34145800b05420b443c180690096013409c8081028e335c1c887fb03063774070856505021c7439887af024e10f421f8de31baa103c20883ef0c2e37642a684ac8097) (ReplayFast.packedGroup 6 0x12d47d0406d96ba50545bb4069898a238a02fc0d103e60bc40598dde802f031c6f6805f002e01bc03483cb20f1017e267805e80d7181451c405f802e41e2013c6b500470b84194401782ce4adc06380170d6a008c265862f05c214a434e401789f6059c063806f00da01ac0b586a3002e21fc164847b0b8634f41728c3711e5005e41e8f7d0a2e1a8c0b5806f00d6009c00b84510fee45043cd805f01924d9c42e82fb1b623b74257814908823644237836b090a43342d342fb82d614c46c988f280bf11443fa87570ffa1de43fb879b0cba3df428b816b104201bc035805f1b5a11c4220862d088e111447984d30a62445c2b4909303ea105c07082f905f61c4c6d191fb06f23dc2269c65d02d601bc036806b095e19ac47081ed0bba3afc269901689f713ec2628c3489f7149406384f58d6a3dca279c5170a6613d2269c6a1054d13360ac913088f3104c1bc42cd85ce3f2c85c42158c024a22063c0c702cf01bc034816709e5031e06384cd059a05ac95b883109a605ac0e888df038e11e4036806b00d208542d292830c9618f447082c70bba196c9ae44d3818e133416692b702d620c426988e1250e320a269c16b0cda47b446f88e70bc625b496044cd82d6134c266922311d913ce064806f00d6133c9058f0e89c3181427944d3818e01bc03482d109c20f2a266cc69018f031c267806b00d20552063cc4f0212031c95b806b00d2134c7be815509621332269c06b00d213140aa44cd9ebe145c265883c818f481c06344859b6e23dc46a40c7899a031c183847900de01b40b5887f11e60bbc35584850cfa19945a188e0890b01b40358ea888f311e426792b488f301a463344598a4a134a21fc43f08b230342f28b7a88b3177c2ec8b76887f274c50685d714250dee32586410c8e19348e585ce867f1954a2584790e5d0ad62c381b50b490a568a0829925f61faa026c04d010109762e2862301d2020402686150e8d093e0988150846b0b8c12c41e18d26187a006d28306dd002e02781b50016371c36c81e103b618546438a9c80131ab40068008824703e421f411f89fe109c19f40838e8a205a005c00b036a020c6e3410b8222121205bc6850c9e116c05b41058e16115491b41018a5220ea05bc4590069020e02781e10b06251a012c6491899002e0da8201009e06d403483c10016008405b8083077a04043bd91830b7a0094a298645122504060da8e5903c1020e1de80b7078206d40348082816f002c01081b5009e01a40ff81e10252460a041d0bd1225011619b863e801701140058f83027e41f2005c04f036a078494981b5040216ac00580b707220ef40418045020a104c080808d02163d347c08f6d1ed63c941bd80e3007e08d43f2877c821704c427d410186a2042c27d81b5040216f400580b7008a013c01280692306047c6458101001e1f7208fd183040216f46799452821706d408581b51e0e0ef402781e10b421aea05bc1b5016e07fc0da810b995a080205bc337009e01a40da824f0126009427d92472102329c1ac877a801706d402780691b8e13ec0f08cad06a20d6400580b708524842005c10b01061e14118825307223d447948fc1007e002a085c4fb0106013c0da81e106b20d443c282311b8e32b42d58253077a0f040228105082618641f3810b024e04c47c2410b87221e443c791fb24260dec7ac88131e9104167bf813f20e502b620b843c808b06d40ff8083077a0e440278025036a01a415080451eb6429471a812303c21c1c1ac92a310c242b4049824f188a329c72c8200808b06d410083910b56011405687072546042a056ccad0b7a0a84041804f004a06d403486ef03c2048c65f80ad1e9d011602283bd1f7d02de049842907ca311465440ad86a2023c8c181050fb9011604183c1077a0e440c180ad09f60a8408f8deb0b560974022870723c64a8c38c80b70b56042a12ecf5708261a0a08fc391077a0f0405684fb0542047404181b5009e371c2d58cad03c205441a883590eda18641f3811f1eba183c7ab411f81c2060c077804521fe042c8259089213a104412e40ad836a07fc1c883bd214a0f040418f5b11321c1c9518861215a38d408e804f00d206d41278295004a07840a885a106b20ad4327845b26c5020e041814520f9020e04180ed196a32e40c18cb705420f041de8391023e478c38c80ad016f0a0485440ad81da060c150811f0e0e4a8c0da84130c2e0802041c069036a227c65c8cb7054232d41de8391009e32bc6e385ab0106429485684190d05020e0568083011e051465c8cb7054232d41e083bd01c21cf483940ad9b8e16ac061808d0122023c65c8cb7054232d41de8391016e1a0c85280ad04621b0a341c37f0f0243f434140ad815a412c7a3909d1f4609b41fa90891016027239ec18308261cf48ef80f51f4932e609c81451ee932de1de81b500d23c1c09c90bd0e1532d60a28fba995f460c0f04cad995a1dee027877a995b39641de9194995301b401a820103fe116c70f4ca7885208048e7845b0905329622d8106993f43a4a164ba7812243b25a6cb4d17160d245d3447384260edc2394c9da50e19ca632c65518c9326622890c1252d325e0288370992b05cc0be85230e75323e044826324012e4e4d289ad096a268235ecb930d7a2182638cc71017a460a646c199084e455c01892108b97)))) (q (q (ReplayFast.packedGroup 6 0x182c06d411190be179c08840db8d9e31da012c66d0042162406d8131004a04dc2e4848b04ba04848a986170b8e0ab408a814c814b00148d2402581b604c43368021285a172c08c82c70292188c692821f0ffe009400d80a5192904462f08a0e81b7095406d82bb118d036e12a8131094e097406d82af1211036e97a863704aa191409884a704ba04ec034866d029e1dd40848ccb02221f0406d878484ab04c464f413b899649b430c85710262099435880210a9215e4287862709fe13bc52d922d029d04de32485bf095d046633685cd0b961254161411187fa20ac6f28254821711ec3008b4a80d312c4010828d06221954225813b03c204dc47e8af30b7601a492b82c505261744085811100a204b2034c65500d204642eb41378b8a16f44898137057625ec92b41e1804216240988af303c207f412e8111029d0786098844b0cda0084401942d033e162c240851f212904ee146831108961954258866d004204ec25484a5026a0e341c582bd03c216ec1828f170c2e14b466742bd8cda0aec15e85bf10ad07862258021285a1a8c0f08cce862319c43fe89210bc62022146c4b10d620a342928578851b12c413286b100420c4440585310a8e1524936860b24d6033440c85790c4e143c1468a5b0e3d202e25885709007172c9d443118ffa19c442d83108ffb179c2f084b713d5121e38984868fbb14a46a943878c320e1c2e647c1980217845b8478596be17845ea477b80420e2495385490a8e033403f8ac28a87150c9a5473d83fa0ce20b2c16519491ca628c851717111a863058f6e8b230bfc066445586e6515c744805d0e510cfe22a86a08203040435981f116ee2acc5c182f30cc20b8419f8b6f0b222dfc2ff881716ca1a144098c650fba201a2c8cb7716ba145c2c88a4d0e7a181c86f459185162e0c1798591230e0dcc11081c7187916465bb841f96a218143c290de867f040435981f116ee107c19f8590883f2e0c55982f30f82107c3bd47c18d0a228c3f986370a8a0c222c8c1f116ba2d942c88c5b04f212c4132806c8b2307c45c18b77020214a41708ab305e604240bb81590ef6133693088a284f3144c2218e43053504060f8810116de2e0c5808ab316ee09e48998b5c84f3145c13c82f30cc2205c403920f16ca48a42988523099a344a080c1f116ee09e4358833f020109e62ff8b7e820307c45ae8b8316020c0c55982f316ee23ac477880b16ca1a14080851b16a216446e790610fe6293439e877b186250ec83b818104f223ea2c8c6b116022acc8d082650a6205249ee8d910e79040640390df225648a439e81092262056408045278a4a291225fc4bf1045032622180c884cb1ac4293857883e344cc2c881f104ca1f044908837175212d44e347c18b2207c41328d210fea42fc17987c1106e26dc3fe85231a421fd485f82f3106e26dc3fe87f71936114c40147fd975227223e0cd930a620bcc69087f5217e1fdc64d8b69136e1f045b0426596f24e5c97b81d113a907c62c881f1156a2abc5548265155a348428b87f70ffa0b9442c88a3143d1ff655a82651a421fdc64d8aad212614c429987c115551f8e25888fe89eb14a427a459183e216443f185290d6620c46c987e78a624d2a3f1c65d16f214a435989d51062178c0e88c9c8b232ad43fe8aae83e344cc0f842f18d620cfa0f8c7e70cba1f942c887e305e207c457b8afb1b2619dc29885330fee2be464d87c18a4646bc68941f1907a2d5c0f887c11d1e178c4e347c18a62156c29987c116aa05642918d12907b07c425a88379752272a178cb5915fa0bc40f847e38fca1f9c2c886b10a521f8c418c4b10af11f8e3588d930a62212a0f8c4511b2632640f888870fee20042118c9b0ee632c47f98c1904c61f8a2c8c65d16f22d7c2c8939716e2114428b87f719d2326c42c860505ae293c5a9815905c62086054852f02f1164635885910bfe2e022c8c5290b222c4c5b345918cba110c289859110691f9e55a8aaf22662a5c418852910421ac45898aa90cb22aac3f38443205a16462c890de9063099455688bf104317fc558481385e642fc91491390a62204c16b48178a664902409c1590ac11f8e06f87e28f531ad43d4480b970619845bb8b5d0886144c868857f16fd1ff65d4899c8fcf2aa42898aaa8fcb1f943f38a968fcb0b9c1758ab48fbb14645a847cd8bba2dca3c2c1d113a51e0e1118ce08ef71cf49154779868635823a3c29b0e8b04246c846c985c61b2239ec1d314990cfe2968f72802f005c19f472f802e2e9a05bc017016d009600b80248107005c041410b802e042a082c0170209120600b84808e27005c3974111802e0442377c01718e11b0e00b8c6e83c7005c0f14535802e14d2356c01711391a8e00b8c508d43005ca074683802e22a2323c017116118be00b87828c2f005c3ee460f802e345a17ac01705e90fa600b83e88bb3005c41b4289802e0a222ebc017154d174600b90808b27005c6944569802e460a27fc017244d13ee00b8c6089c3005c88e44d3802e43ba066c017019900d600b8034890b27347008a4688f718142ff8b4e88e30c3c1108277230d11be28d834b09c218a431587cd0ba1111e2ba8fcc888b0b849dd42fb85ca0b5a178cfe716d107ce86d800502d70dcc8dd918682cf181c2ff8a4a81931fac2c9831c818f178c2ea89ce80df) (q (ReplayFast.packedGroup 6 0x19ac229887f0c320e1c09091ca90ff0084066485f83ba38b46b98d430ac61f5242ec12f0e1507c60f886bf02211e16009878490b72b9425a8ad28f9b296c3e641f1822224040f84831856a1ffa40dc0bf01820c2432341f183e2296c08880130f9a12c4a0193b1192e00cc0ff88fc8f831f043f647fd99d2216c41e41f1802620ac088921d106e1ff440d810b03e21fb240dc0131056044490e8831107a200c42d84b51036180c3038bfc8ffb1dd46e587fc83e304dc25a81f09057008408886b30c3e186431384e121b2202c386c66b07121c32405c4cf02211dee00987750ef620ac4258e211015216e42b884b1f7921064208a3090af1144400877319324bb4a0f41f18cba33a422887f70fea42fc42b82770c46182c94b81f110b217fc549485788a220043b987f7283e0c3c0f888590549212e4258a270bfe28a2425c6030c0e2b9a420c80d163920c641b88311f7a483430584b10a62245a41ec91126062cea41bc013074a208c2f1810b05ce26ba02cc059006920c632c882322b120ae3ba82230ff9208e009899b0bc60e9240dc98f0bc629ea409c2f31edd202e5758add096a3ef2404c013133e2af2401d3f514ca180c5e847ff8cd6432a3fec013144e178c4c147cd80263ef4674865d0f9a26ba1bdd2cb06f6500c19d83708f9b004c62e90de8f8312d409b4785935e178c575477b80264fe4565477580262b9c2f189aa8ee318243008a8a835f28444d48993035e26f2354c345169904460888577018d089628a8b608347114440087730fea1d5c32e82e70a12342c445830f044a3b0c0d1910a822344cc08846a38cb21a9230bc6770fee450486692828b8b056404a897c8b271d2c3ab9112842f2b1c28a8ab6822315dc08841f1967e304c54481af84461422088c111035e004c33885c4835f164c2d581f111ae31dc69087f7100245043b9861705de06bc14c8217061d06be69087f5217e1e9c64c842305de20043b987570fee450442082991a9e4e4c959830f030606ba30bc013134e179c55741f18ce2004c2f081f08b93144c56a4593822219c400985930b8b1ff40f84593802619c40f885e70bc2164c505899105e6088c9258d208b27004c4ce85e1134d12060a48322872f25a4992851314dd068635481a10c0228ea0b2c52d072d05860878164825b14a435a9118813f18f445940239402145c4f6401380260584240802100461bbc09686b1098e115c09a809f0a8e2762243c4c72761008e0098161090249b40f5802305221714a3440238026058424085c504b6032c164802286cf006c1b3859306aa194c01091150c92190c31e84868a4b044c1ca44078ad2183c88a41618026120420380210a6a19bc09884cf02c2004c24080210a6a185c2678525025a1ba435143398b920ce428b85190bba275a0b0c6ef00621a3c22b810f02c11a8e3518569056a4ea43ff91510c451b3e065861a8d47008488a83cd00fa183a2e4c5c904ba146c2ee8b9e8cdb30142ee8a068c2f004c24085a906a2101c2e5868f0b4a18f4324813525e60aac087854f033231ea2e5c0210b5251dc2b442ab899e0aaa2e4cbc70bba27a2292c013025a120416480210a6a14922e3cbd90bba27ca2e2d19506be4a0c33681db056a432a096c12d090116fe1de800b23d116f69d084b527551656408863d0c861924456921d0ca61acc46b861f13b230b4216906e880f204431e86430c920d64456921d0ca6133c1e683c3185a101c1298623085a186a2c4c64b0b11164e01085a90b4a0d9c30745898c7a16222c6c5a906a6164a2c4c951058515e626288288aef19c40584525a06a0ad4a2c44818ce202c4009438b9a4220043b987f719360bac598879518310ce628b851917150aee2c69452804b147434e40138026009435f80c68027009415785250c160ce4012867105760e2c2ee8b3905d63dbc89980128717009415d828d0672149430589bb14120bac6e0881b24e6348425a913313d50aee32c83390a4a182c01280c70baa178c4de82eb0d4a206c85f92730576120469042bb85760e2c4034525a4da188c13b8339004a031c15784a5226612a614686590ce212a42ee8b3900261dc460c44a98cb226ec4f58c19096a1dc2252c5d50bc64fdc4de82dd05d6165423d88bf09030d5c225447b8baa178c9fb82bb071623644de42bd896a0af4009444b8baa178c9fb84b513d90ff615d872905190e3659c85dd13750e2e2ea85e30c0a277a011c0230aee10bc93642bd8bba27aa157c2af05790a3614689fe86730b24993833907160bfc011842d085e4a9a1c5c0250592239219cc025018d0c4628d8bc4857b283c2ee8c0e857717542f193f70a32277a157c5d50bc62852146c5dd17f5058e170852302c62204055897c832f114c0cb40c792ce031c4b387cd1399009601286b305920a3417f875f004505560a8804d02a90a3601286b31091008e359802109c2008a12ec5170a36276a12ac2df126502e605c828483c330645974025825a009209dc863175904de4f985e317a904b63368021071204c4267877b254e1c2c93f845301b60ce492b81fd020a01f408a812c82331a44313410b9386178c59f4069821611ec5ba4025804a01a408c860b022207d42988cd4823300949368cd5098a0782012c11100d2009429890b718ed036e32484990b9100960888069004a) (ReplayFast.packedGroup 6 0x13a69958835066213a200ad133002a186432e810b0ce603cc3fb84358e3e14f428d8b08842b042c33881cb899e517a079cb17160a1804032c5192511005632e810b226600543388065268e33d43008b05160e110c21a40658bb2148c3f480498dde02c200ac10b2266197400a81a1042a2c2a00ac65d0ce61fdc3e3928b0afe17fc2cc80490fb233bc3fa875719ea4d1c271908d0396347c032835d01e60052233c5ff08ce4c6a284c65d0a1109ce13993d50a262f82284c5090bda1faa26ece3109b91b2e300851b10691b1628d8a548c2f2044456858720aa08240ed45698bb216942d48649114e15a2233c467251110d632e8617086a2c322dac0a90b691b062268a490ac11ab608483430f9d1a3e1c886c682370a64085868f05ce046a347c2cd1329082695580b08237197414c931f04124e4a089c11b0226183a274c72917890cc632e86730fee1f1c9458b630fb217fc3fa87571936450467484e9066114de28b85368cef2e3428c8bc88c33180c3008a2e89d317fc22887f50cba0d7467441b1993606c2198c04919de15fc32e829b0396347c032833101e61b0436284e9226111be565844914450bde0e3834305ed10fe28c883481b719ac06d40e3896a11ba063c0c7087d02b607180ac895300ac254447b882a11ea239c0e108e517ce06c88bc8897030422545d980621a3a2e6c68d0be5172e28889548b6b145c95745ab8a2e345229ec517108d12a600e86ac892f037c24b44a5830e1e2223dc1870a7911ce209894288c3146c530444b818a176221cc10b15ce112451442f78d92509c17b438da6ae4d121c3c10b0ed63e821bdc10b25110a961d2860705490d762bf931b08c21bf219ccc090a2e2f72189cbd50a2e3002160cacb0a2e2b72146ca7b0a2e299212ec39704ba088c5f1425d84460972139d3d5178909769b28bc884b7131c47f4163817e058a113c25d13d214644eb41bd97ba2c847718a6c836b094c6ca41b190822c820d1c6b50e4504de05e838682230d742d4410ba266042c09b8111255606c4157801311ae0c0c41b867105a2068c6e88dcf04ee1fcc25284a88363042c0888137255602a41f7801311ae0c0c41b8231072219c416890611e72035c04e86e70e6210e4209838920b906b62d286490c7a04ac155410b826e042c08880210dde235c225410b821619c4009813711ae0b44088838d034609dc0d880cb060e4e1415786bf06720af4146867710021dcc0d682ef0eea51c440441ad835a41820d8c10b034609dc09b88d7055e096c41b847b095106b6189855d2125068e09b88d703d6188c15e860b05820aba085c10b022204dc05e8013070d042e09b8111004206b430c81a3000a13fc08584b106f61914386410b826e068c13b81ad0c16235c41b8f6f0f0a1b2c08541a3835a182c09b85ab0ce2004c46b82d105c608c408881eb0232189c345837b036220dc181904f20163dbc108878502161fb40d18a18836306f40ff81b504b106b609b86710026235c1688111154204841bd81b1026e188c2d588d70222004c01084ff02fe06b42e692cd106e0c0c2da906120be402c83483bf04e63b6c06e8472835b04dc2d588d70462004c0de81ff006606b41f388370606418482f9069207a105c113444b802619c4225437b8962004c335838906f50e1e0ff87fe83630e1c0ff858b0361172696b8bfc85830b047b745b5802620dc47c452587a216d2225c10f099e04ac63e43fda62e2e2428a8bbc86cf172456541a1965e145c58c4137826e172c08883fd06ce06843bd937307e604dc009844b28f10d9e010852d1a5a0d741b386490a4a183a0d0c1370342172e358926d03d62764217934b170909363018bae83431dec3e081a10b7a0ff4009824d096204dc08883390f9a48340e385310b4a35242e541a18ef604dc19c81a08f8304dc088801310161f023e6c3390b7a437a3e0c2e10d66187c4ec80cb085e10b418483cb281a0c8a3bdc3fd022219b64569055273620421fed133026e0ff415745d588863902188c72906222e72160c013074a175416043fd82221afc0098137270a0af41fe866d10460c0c44587fc87fb0ff43e6466d8042004c08886bf10361acc09b82bd0a5e189c4ec861f019610a4184800f0ef61f44267885e871b0e342ea85e31379171e5ec84b5180906be56f84b51599068609b80131f7a068442b81af0bba1dc455f41af835e266c4d58dcd1305112e33684b50b8d0af62258671057a0a369fb828c8ef70444359861f0c1604dc2ca877b10260aba09bd133026d07c652f8519150504de0f88111002604dc90e9283038e1f0493687dd096220ac97b889c8f8304dc088919506a248740f880210ed61a3c41885688abf194c727413782221afc0888137071219ac3e084b103e2004c2af876b10fe1aec229883724ce12ac298811d1119157e0ee83890962004c338889f05a20c0c41b90611fc6157c3ea489f8cd6008435990d91036499c255819d09a52276562851b15a520ae358860b03ea14c48d0413782221afc09b46bb8d762aec28d8ac88f432b8428b8ace8d77146428b8ab68d432cdc28b8b20826f07c409b882b106e044400983890d421aea09bc7ed0a2e04da35dc7a10d75222e009867103ba0b448308fe30faa145c2aa9093026d20ae415887f8042004c40d81f10ed6058c08886850026))) (q (ReplayFast.packedGroup 6 0x162608d82c9026216223bdc60d0b020bda2c4c5890b4916ae1648908829b04c40a6411b8ce21e1408d4465a2564d6c7d0411b802a235c08d92830ef61aec08593af035d046e00a88d702360c5e338878482374a0c3de877b0ed619740858675035e0c5c3fb93ab0b7a1e6c2d5834308ca046a3dec523002a1a142af477b8ef60b8400a47898c0206ba3c2c11101611dee32989771a6d1dd632e914326cd1d5e0e680fe8e9b262c30489d68e8b268c4fc89fd101a263239bc9a113e6262c40689ee804b1ac401245ab8b564eac18e8a530c0229d2399c4b706391ca6302860713111b0632c928125121fdc35688590c0a2622356c9910c122772354c883144119de5ec8bd513e63c34536462d931e145c4c5461994fe17fc53d41c18382080205bc60f016d178634983408bb713bc0a7424384864ffc9c745b38a32145c52841b580aa06d20d7cfa1035e4a222d5d3ab0c12180c18e8b9680db0d14036440f881e30522d3c5a7182115ce01d874c884b10942d541af8cb619740d742498ae60bac12445afa5aa22122d5cbad0c122a2229ec3450a7a176c35445a784462a1a039cef11ef23d0484380732041166641a84748ae72cdc1738ae48ad3248448c894082b7056c1db91291e1514f62ed85e1179d0d1e77b908b073e42221a2c347068a2f4a29bc83515d5135626a82eb289d0d161a2834917550d1e1a38349171d143628693010e65009634280248a1319043269284874b1a34342800f1a0a0e9226bc9ad13e228144cb917b14350cfe2a4854709c108f611e833f006911be2378eb0897f12fc2d885b320e912fe80785af203511be807839f202511a602d836e8873034c8d443a5881a0f6a0d5c0d903550d9e4f183d113f50bde1118d00842f41d480d85b321050856384876906921664316895283971a1429187ba8363113436083370a15011632d86590b8d005633881cb0e1a08540e58529002a06c421c82e3015204948728179008a515a10ac1cb0362005456082150a2a146c56b90f5159d08560d88015039619c410a870d15cd08560d88015158218140d8936106f5072e00a81b115c219c489987a1042a2b040e580b1002a06c48998acf08721d1496e4215802a06c45709133159e042c33880e315ce02c40e5d133002a06c45708acf096a08520d8c1cb036219c438641b18362072c00a810b042e2bac94087f7193644cc1b384e5074a46ba10bc1cb08a2042c00a81cb03620bdc26584691572085a234c50f0a821ac42b942f7928a1ab425f41b1821600540e582f708a206c481692890e1218a43b48ad3158a210c57542f7802a072c17b84d704c90bde0d881ef2255072e23481ca8553288c28b8a2483970aa434380150216072c89982c108de14dc2cd41cb85521a1c0e58015021619c417b913305821c9c5c942f7a26619e43fb87d90f8e1a1c160857f0f7a0bdc5b142a9855211a627481ca855344cc00a8671055211d42ff88e917250aa689981cb002a042c33c87f70e3e17fc4258acb0e8a3d7a0e5c0150a7a005489981cb0a12180400a810b0551072e08584690ce2072a234c01508d214f689986ba8a132adc25a8aba88eb4c145654469802a06c408591331f420aa6816885a836317fc3008abc823706c43f54015802a0aa432e810b0cea1fdc8a088010ee61fd43ab8c9b023628ec9b389be88cf19dc28d8517174103263cd80c8866318b423a42a98552197408584688553005432e810b0ce244cc58e82a908a21c3435f8b0f16762bfc25b8446855300548998b1d118a19740858b33096a19cc3fb8c9b05522c3c05485ab168e110c59481970e7e13fc8c382f3047d0aa632e80150ce2042c8998b1d166612d42238b3b0397072c05841b18af6169a00ac01509d206c20dec6151d6106c600a8451226606c4394865d021619d43fa87570fee326c0de85ff0c06200c53d84b505ce44c42848619055106f600a81b10e52114432e810b0cea1fdc64d8835037a14f41988ee314f50cc632e810b08ce0cc20dec01508a244cc0d887290cba042c33a87f7193615a499981bc8e53005408586cb8cba19d430bc7f722821d1a2dac57f26360bdc94541b1802a06c4274c6710b6906c6274883d002a1974085913308a219d494487f70fea06841ae81b089d319c42748209002916d630b80b089d30054085865d2266114427486750fee1b2c5978b251632110c2da46cb8f8e1fc45b144e985c6442432e81970e7e13fc9b5837288a3132c132401589d21144085801522661ac432e86750fea42fc3fb87c724e6132c29486bf0ae614c42a087a70e521b2c5d692f116a51ca65e1932b14722e42386c6bf0161114622884e98ce202c435f801488a30054899810b25b614a426586b10ae6150417e883481e71804585401589d2005432e810b226603cc33a87f7193611442b486cb1dc629522b4cee314c5114632e86750fee326c25a84511dc62942274c10b01e61974234c70d0ce91146300843e886b11a45e240f3802a44cc32e810b0cea03cc3fb84b528de10d200ad1330e520054085867109d203fc0e38451106a0e1c28794770ad202c2228c4510fee326c9d582e722621424443861988861cda274c10b14b61864274470d90021dcc3fb8c9b05c61c32394c2e3002a114440087730fee326c085870d81fe071c73446198d96197429e83311739) (q (ReplayFast.packedGroup 6 0xd9e50b8a1306ce4c62382c10b20591c068eb861e8ddb2b4428b8ae286b30d6405846c58ca64322360c10b0ce91ab624f849903751a3e20883f10fa519ee01e807515de03647da467793362a92121c27d048519ce1db839d1dd918a638092e8805b004c8624019826219bc89a802d0052006401591dd1a7918865ae851b16a1044e696811315b1172e1a185ca82b7056c8554083a22a169402e808286cb2de42998b6086a70d4c1b285d08b8b2f6c28b8c068b87281428b89f087ff3a24a2b8343079e0ffa2dec5bd13d2144c4fa45bd8a22279a2dcc9b50a2e26e22d9c1d10b65158e0e981d10c5915562b185570aaa3eb22b1cfaf0ac63fba2d9c1d31329091e3a8874b040e48a412385c505ad16be605851717bd0bfe17082ff0645166660185191761165e58f8517166914de17085368a0b16cc3628a6283fb04c4385810503fa170a27ad059140d13ce541851714d901e65918078899b2c7428b8b32842b145c10a4465826224240268150870f0e1c11344478a362c5a1adc00d002909b61b7846927e509868a08c9b0a4d032629780a72121025e29780a706b501e658a8511162d0036085913309ea0034054852f099a25f2006c4f5001a01be35990d6801b111c27a86b321b2098400682e5033e025c993860b218a119485a865d0191003617084f50a5e1acc279844704c2462c0bf80cb07de01bc29b858f03ba065c28285cf03fe00cc78b83ed0d3a01e46a58df91c6636ec7138e1b001a0384044826d0822019c347450583ba14bc887800f00f21a7440283bb1a9638cc6bc8e3d0aca1f52279c63b22c10986037871106121acc3af864680df13d435984470a5e0b842c7859700de02dc6f386b3016e0b840ee830b0a0a0814279817f12de051424082608b2f163c2cb86070c3212d49fa45058d66489418c861b0c4113ce38885050c8d01be9c286730fee1f1c03781d109e5141635990d90a5e0f8405b844b0a0901be945844900dd13ce3ad879b1936163c37687450e6e144c2798859131d165e2c793851b7e16f229bc11527e509866b98d971a86315c01d8260888f13d41328125096214c429b86790fee4504460829925fa364c22345378152228c1ec90568a4f0a6c48f82d68a3f30844a4862e89eb163c46b81d583ba0192064c6750fee19c4944885914da07540648a7888cb112451544479752260a21fc3490e6510963fa8801217e1dcc7a286a487a340b429b42fb8c0a0d2c94486291c4508662c785ae8363147c0d841f98a5205da0bec0e10b2d048e0cc8122823716e410c40f982fa03e439d40e38b323e82037c8ab15150196085804503f2019403780e3023627944198bb68237218c3938a07143214648958fa112ae0424258877881c714b45d6932f10c61192037c06503f2038c0fc806507e601145d68c0117aa218c037406582360192071c3f307a2038c47489e481c70bec4f980e3140d0f4630289e5174a2e440e8943485f71814393424b8a36257a0fcc0650d660a2c0fc88a2848b44dc68e41f985ca44dc86241f18f520b943f38e8e82c70f4433d411b8a5244044519165136613ec82b4065808a019408d8163084a004c22487271331058e08d80650026058ca158245008a07c4009942b03f219dc4c741f9808a296c00992810fee1f1c0e8906d0b3e04241a181f883e3004ca1581f1048b2ea44c441f1802650ac94087f70f8e07c422c8987233a26520f8d2810fee07440f7906c82c7046c0328013008a1dd412587268237011408d8425175a2a2450781cd02c614b41708a89039a1094609936704461d44850820702b21c141224163a0f62f5208dc0650026011494087f72282058c52d811b26ce1ab208dc0450236004c94087f7228249cc35a804503e2277451c852713ed046e00992810fee450408d4163887e299452d8a570026058c9d98a7a82c7004c94087f71936450493982e10a5a296c4368a5714720a6c538810902c605dc2a1815905f6191a21fca5700261ef20f8c1cd03de0a7a08dd3670d8101960858447008a01940f8811b0dda50ac4c78989087e260a0f8c045088e019427a842503a211240f890de89eb01142238ed900cb019435686ec80cb1d5c94087f7228201949b38a5680cb4a043fb91410cb213d430480650b131f5414c44f594f614643944447888e011427a877513e6266450789e50696162488392528eeb046c94087f70d8250ac4c4898b0a361c7a360c9dd13d6146c360444785e2111a3abcaeb0eae2a22223c7c1008a1dd429484491456297c536865d088e12dca0e8a4e8eeb2bac54487e30ee91f0627a80450f824a043e6c7f722824d9a3e0d2810fee450492a8a6514ae1ef628d872994b640b2376c9990892283a356c9ff13ba19de28c86c08b7b16f43ea81d1096a19dca15898a8b7b167c6c685c725021fdca15906d08d6299a2c4c99925d6283a26cd4090f5d0e1e4b683108497011452d421f83a222aa105cd791b3a082c62f40eb80fe03aa08dc7290d5902de1708902808b4a0c2bb804509b21bbca3b85a50b12046c31e864b0c92080409486ed043e0b1a022c57702ca16a42de857706be0d0c08585a528ee192c31e80b70ed6011412540b78ca6176429184b3016d092e33c824b070d16f6294867101621ac430f89d9085e46da022c0450b7a4a222c4d2830b111e1617082c90651) (ReplayFast.packedGroup 6 0x24ac352430f842a0a340f282e110410b760f28215051a071415483a10582042c15481e5042a0a340e286cb07410a361cb868505520fac0f2850f0c5a25b42af828c85530aa40f286af0ca20b841b142a983ca0a2c5b5421583ca1414287876b0d0a249422782a900260e1c3fb9141042a0a62154c00d0d760c4402281cb838e072a0f2c33103ca0b741548387061e1fda1c3c44f25020fca0bdc17b04424ac2187d141089e0a640e38045070d0aa6198830f03ca0aa42cb430f866207941f680a904820b74171850f22120c3c0e3837307c21016343840487c310241f0819709fd101639385bc861f1a1c2cd42d985c64a0417587f71002326c3b9882105b20c3a1f6c24107da068216cc27702b20b648c343ed84820b8c28783e506250e865e9851717fd0b760858597089e0aa6171850f07ca16ba0f2c33107d6141451a84f305d619641f68405055200b4009928103ca1fd42ab82dd14c618341d0842106ba0a32210d21d01611016150801487db0cc41f58a3505d600540098e8e87d729ac28b8a8085a70bac28786870cbe18342c08dc110ce206464d87eb1fe6110416943c99536145c54f43a59342145c4d2437da186111c58443318ca21aac19883630a1e249434290b500f20bac0bc876a86c7240c1cb433185c60cc414692e90c160e5c31692550ea21dfc1be815908a60d8a1d0ca7d0a2e299a1bec2e3146a0cc4146862d24aa1d2c91486ab22620e841544363872e143c285845f05b90cc697482e30a0a0e5c51a86ab0a1e0cc40e392830b4a1924453858d15ea0d4e21789d886630b8c1cb850505ba182c287868705321d443bf83310b4a19242bd88a70bea16341e7909a86630b8c28283970ca2143c374853f1f3e41544ba860f04ee50bc4bd82a885bb29fc28b8a6885af19a43288685232a160c1a993b88173003c05c876d03ed090632980a90482436c32185cd2229090634582098a5e0b8c6b88208838b071414591868477437434482770eaa36448248372812b025460d42378d121d9c86f81c721ba0b5413b8221046905e66c8810905361d2c8a092290ede11c416a4123824605e204ac23b04ee025414c8755228208da04ac23b04ee02545a082eb04820b543b38c9b046f1dbc11b81eb180509060e3823b04ee08841198235151908ee04a8b4105d60c3c3b9809516820bac18782dd0ede071c8a08c9b05360b54084822104821a2411d8a8d0d920b5a120c221038e09043648a8d0446305a120cbb10b32146c1b14237812a2d0460c913317ae145c34482372882090454682e307920b5e1d28bb0846f02545a08c1904ee088411b8a8d05c60f2412c90cd176202545a082eb0e961d548a0912124521dbc16a82d7183205641988599074a1a22198c33114720df2198c23706622a321f2c2eb01520f243b7914119360a6c93782d68793306413b882106e605642024331866202545a082eb18350cc6198809522a249b20b1c61502c50df62728bf086631c3435f8b7b066219540028df908aa0da429e8de886631fcc0638dfa812b235c04a429d8cc20bcc40b41b1853a4b843a9859d0f0e0cc204ac1b1012a2a320d8c37d151a305c0d88aed1b960bcc60d437d9806144428b837d17e106c635982c905c20ca413b828b151a284c0d88c16874b180460b437d925a2f5a1b1c94517ad025660b80950ec644849b38a12812b088c16d82d502b20b9404a429f8a520b840c9876104a902563d4882d0a520b840bb8145021205e40738095110209dc35a828b14262a3405581cd06c60a7c60687510c0e24ba1b1c6c506fa4a8434f43478a0223320afc03f01e2021c033842104d214ec94d870f2426057c04c84e307de0f92083c6490c96041a190cb5b07b10c060ee8d79055b4d34152ca0d039a2a1a14bc615010203048b483a484fb18ec34591250642052c33e42518f2a4c7a124cc39053508ae2468286842b071c03241db8c06088c2fc829a83b309f40d841d7802650aa0e5c10b01fd06c60e685b704564d9a0a6cb8305d62c0208fd23f07d648fc08f83c50c45047e329811f02871acc05b411f829a047c0a18827247e024c57a815b0df60f9a0adc1d903ae00d20a6c5a5236a48fc9748587023e140c0a18827016216a41af8960823f056c0a686950d36047c689415ba47e19249db85e10a1905360a6861d0395053691f91150126187c1f386930d66030421381b10a0e35a422d86c30521047e280811f09fa24fc342861f0f7646d42a6911500ba094421380930ca613bc29f81db120e1ab49d383cb0161050e358861f236a10a49ba911481ef036403d40c993820bac50d40a781ee0cec3894097930a0f240e68a3680e74bfc532401f803e14bc05384090df6484404b8363081a032439483ed00a2163c23483cf003600749f989b11e22140c8d08143002a01ca0a1c69900a2163c00f84690686187c30589d9028616cc0ad8483055a05320adc21502b60a643a887550ed21a242cf85550bca280a10ac58f0c0e18641068994828717fc5d987db0efe1e5c6dc85630e1101ce34c861f0c16469437d834303fe0c0414b84d713b2199437285c10cfa173c25881430af601cc0b3815b176646cc3ed85632809056e5b6820d13a101ce2c7815b00e60d1c26a82a5042a0922039c5e50cee19cc0394729803e163c234879c89af0b4431984d7142d))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc7c585010d7a4042059c04320260fec7d980e920061f8413383212015026e0db8fb301d2400c07e8f31202602748078059019e030402883c101360fbc1fa9011066e0d1c1b58f8b08fa06047a9815f0166406a04dc1b701d2400c07e8f3120260274807841303ca033c1148fc7075a026a114c1b700b207946c28d8707820144247849109120cec161864f0b42312c1b683dd0a564fb408041b7813a403c02c81b71f65089e3c891fb0c21083e1fa901107f6249c80641b79d6202b480941a19f1605f64b5901081fb404c02c809d201e03947588fb3015b12442f98f6681470394758900f03ca033c01e80750da2404c8dc8610813b123402cd013202e01642ae8fb280ef4b348084059a02e016480780771e623ecc0428067202607940be80a3202610540f280ad1d6203a480182631ff6090c3c8878f23f6484c04e88612021027680980cf0166026c7e3822904620272059c3ef07f60f1419b900c815b061c809841503ca033c06080ad0f221ee421b83ef07ea0fec808900d0a72473a056c1e52472253a051d01b1f66019c0f2901301461ebc3c8878d015a1edc309847a815b07948fd826e81473ecc042901303ca05f203bc059201e405c03b901720220ccc7d9818701ce400c0339013082a079406780a31ff61adc64740a3a022039c072901301464a7c7588ed10ae63f1a051c333202610540f2923c80ef039c8019013082a079406780770da21b6c8dc8731014610dc056832b07de0f1480d4077a02610540f280cf00ee10f2051c1e5202610541bc40779f66019c809841503ca1e443c691fb00ee3aec252407781ce400c06082631ff601dc1f38033045d01de073900304c63fec0728eb10146404a02cd013202e1054113807720220cf402c8f3101ca039c758900304d2098c121901b1ff61e441e292390147028c2008229201a3b442f84059a02e404c20a80590dce1cc41214059a02e089c03b9011067a02ec0598eb101d2400c7d9826904c6406c7fd83c507de443c04d908f0a423f1c7a980fd036e0162059c077202202cc809841503ca033c0d086d10db61edc39886cc834307944a74077a02610540f282570f221e3c91c921300ee400c07380e91e62253c758407783ca404c6c28d8704d2098c80d8ffb00ee3cc41fa809b1f8e06dc3d5900d00ba083c758828903423eca144c0c101760cd41de8035071e440c2dd944a841f083c58140779ff6404c0728eb1203201dc94f8fc684af079480980cf086e0fd479880e70926400a113d013202e10541138f3101ca090c7588fb320260794067825684bb125480a425780c21e443c69239094a000403a424383ca404c067843c844f404c80b841503ca033c04282431ece018c0c8822684873ecc80b8187010a404c20a81e5019e090c113c6f107aa1e34271843707de0fd4113424383ca0184758807f11b612542b841e5a026079480a81e9876640620f2c391202603046c28d8703ca40641db83a91d62403407480e5066a12348018f311f660e3c24a848b202e15740c38f6700c6090c134901b03d21702121d013082a02140678eff07aa0fbc1fa84e3044f12b480841e984c630ac7fd41e5a026403c1ce9018839f0ec480c41c5877240620d0d08f1ea5028615a81fe80f31e3472a4023997e32f434e401f8046007c0f281c501421a8403c81a1101a44b497540a1803e07141738e0104ba008c00f81c51dc61d8c89082dd0531008e0e2801f03ca008c3508079101a1d8c89093670b71008e0e2801f05ce38042de825d01420b4c23b92e50045007e0e7801f038a1e840ec83a4839f007c0f283c880f30794266401f80f2007c050c1e5038a0ce435081d909e9007e28784b3039e1aac11381c50462079400f82d70c51007e0e281e505ba007c14684770341007e0e78b6b03ca073c0e28231044e1aac14880a1003e452412b83e303d20dba0e7c227038a08c414480130b5e090c17f85c3039e088c2e24289844e071411882ff05520a2217fc66d01610aa615481c505fe2a642e242ff88920712154c1e5038a06841d082eb255a234c21a838a851307142d784490625090e0f282eb0b2d073e0f281c50d0e165c1d081cf048501e685a81e500f207142de81cd0f31089e0e281e506fa089c0ec846683cb0aa414481e50d0a0714287855f06220b0610a800c85530a240f282e1038a08c4160801305521acc48181dd1af20b760e282310ac61f5428b807285831acc144800d03ca1a1417082ff05820c4c89f82dc85ff194c86a42dd838a0bcc14486a310320a3464d880c85530794342850f0abd0a2628781e50d0a157c14483a1062207943428444851b2ff428b8bd0851307140e9850f05c207943428d830d66240c0e282310b8a088c8c581dd1aa90976501851713dd07960f285bc842b004c22441e5838a073485a81e50fae4a3c08587d683cb0714118821503ba1dac170850f0d5e360c0f2822904ba41542e986d90f0a0a5a10ac1c5039a0b84118850f042a1f5c6c1825d04e7462c6ab4215838a0734085928f21690796357880e838b0aa414487d703ca085414681c5080a09ca144c2dd03ca0854146850f09660c3c34882c901520b8417f91bd0e7e0a22187c14303c90b760f28215051a071415482dd062600342d742dd851a0aa40f282dd001a1bb433082f3061e056492e8767103e) (ReplayFast.packedGroup 6 0x36146c384f080871fcc055400980061544004900d00863ac47d99013006e0ed42659014806f03444a780370dae1d0480b404da0263ac41da825d08dd010e7d990130006002480680430002051c80a85510ae20134807839b082601dc09c8f6680ef060c45c805b0e2901361de84a102a90026004804381a63eca004c009202a051c0268eb0801300247b38043009b31e4809404382723ac2004c043009a1e0437180090132403c1f783f900ed013600185510e3622e47d9400990d6404a003c94f01a231d2001d0130006013480a85651f65000e004900d009a4054809800707223ecc00183bd0272403c7b384130306016c3c6812680b746e48ec8379002248ca001ceb120263ecc0019017001240340269015000e0e4401b8f3102d23e2c0c082810e32478c02d80b2806f038401b894f0da61b5c909871b013236bc39283ef0341016e7588003202e013480a901302d23e2c0c082810e3612845f9900e8007013480a9013000e000c7b381391d623ecc1c884d9107d000e809804d202a001c1c8819100b63ac403d91d924663ecc001889480b7013408e85310012403402d800680f70e4406e84150ab247aa02dc3bd094d002602690152026001c1c8805b202e3ecc0048f670272226c758400981c210542ac80091f1603d456d400982d20024798405b9f660d0c026800700b63d9c09c815680b7060c809804d202a0a0438b92130f563cc40b48c631f1501362678006807b3ac46c39239129e01ec79885a3023618ca003c04d028e3ac47d98007201a073c01e80d900ea1b6c398901301361ebc80b404da02a045c3e293970212013457b805b056e164c14d405b80021192026c007201a40540268eb1075e016c3e285ab0201016e3e280b0800f028c8078007028e3ac409e8fb3016a3d9a003c0a3201e405402d8eb1015a0fbc8098fb308260e8c239879123f648e41bc80070d0102b6051900f0746045c5168337202202b44308f310f0205a438d8fb31f16060405fc2812025016e02d8001010102d62f990128147028c087811700b6201419a836b006a183c05a852f048240540008d851b0e406410e8eb107721f442d189c7139612d43e289d2816b045c6c28d87095206e4158404d80020132059c87d1ecd02b61d18333083248f44a740a7a01e21841bf9011109a12fa051c021203101e606b83ad013101861fd872c8003018479880e72006000480b8fb32026157420a81e500f21c8438e40798002405c7d981872026157406781a680c3000480b8fb3030e404c2ae841503ca033c0be843700b32cb43c9400987f64fec3d54001a026000480680091d622bbc36886d72372476438d8611201e123425090151ece01e4805818f1f66159479b40098002403480980cf01ca00247988fb3201e123425090151ece15940af86e30e3622e2004c001201a0394798804320260fec308877d24260302000d013000202d4209900f091a128480a8009057e016480581e501d20ef40cd87e480b33ecc75890130aca018475881e5129e03dc79880e70b45002680980010826403c2508f67091a405480c81e5019e029c75880791f661c1c8f185650e6a1c6425e856b002615b2000d0130002028c80a848d09223d9c0048eb101363eca004d00f00b2079406780bf01d2400c7d981830012098c7fd81c3045a235c18240a38002028c053c4b100b2190432680bb00a2029c25583350ba245a2053c0a700b1028e00080591d62028c7b380a7857245a2051d0131f6601e438387311ca901e67d9818303ca404c0678be50f860a840018303061601e2000cfb320160794067818501463ac407490030336099c0009015091a124480780091ecd00060518eb101d2400c1868267030a000479881e520261594042843901d62292051c18500023cc40f29013006e026c80a8565013b1a04030c6d70e363cda000c1e52026033c07280e71d62400c7d9830d030a026c80a80790002018204dc48d015a403a03cc5651c161a0202cd01300b202cc79880a3201a01e46c28d87082e104c208901b201e404424c849f0802471a03cc09b202a02747588fb3202615943fc80a3201a3ecc04e8eb100b2404c05d8d851b0e000c01c803b1ea63f1c03c900f0be63d9c251849b014d01e60598f311f66039c04e8eb100b2079406784a11ece168c614406180c2125c03c40a38136405404e8eb101663cc47d990130aca039c801805903ca028c33d86d70db61c6c3988243016a06ac185830d201639eca1240b381663eca0bec05920260fbc10740b3813a3ac401b809b202a01640f290130aca1a0436986d724261c6c3928f8b036e403405983ef07ea05f20dbc09d1d6200dc0f286810da6484c0afc7ab202502760728f312026027480683fb013640547d9856503ca033c3d586e30dce1c6c3988437016a0a0207ec4a11ecd027604e900f01d201646c28d87066a0ef47e184990b82188a04ec0e51e62026c80a80592026027480680fd07de0fd4493901081fb404c2098fb3013640540f284730f221e3c8fd9213164e03060728f310167033c04c409d9f660394798901307f60cb4239409b80b2027480780fd1e6206dc04d900d01d2188c033901308260fec060900b03ca033c05981fb0aa2089c21b40c19f6603a4801808503ca404c0678267030a1b1a059d01307f6104c03381e509c6)) (q (ReplayFast.packedGroup 6 0xd32014c09504d600c2004c00911ae1ba2004c00907820ef422b800b0ffe4f240958d7b1e1e22d4320802880632d0c83340298256005404a82d1001600044498217085e1b3c4ec86b102c2495a004c009099e04ac08781508013133c00440118a4a2fe2004c457006200a4017800b009e0f0c1c280090cde04d42e88683058e067c03f80cc801304ac1e1838500161ffc9e489d90d66051463e40078706194c24e834d025600d40dd94768007030c0cc8107006900067d980031ea600440c3901301c215740d3871923c60004021809a80030044809855d01c2001c798803d201a000402683ef00ae02ac01b8531001240440018f53066a014c22e852d289220ec5518f671a0e00e40de404d8022404c2ae80e10012404420d818700b210ea021d013201e010c237839b0099010e0049011066647ec23c9012807b00dc0038f310022404c2ae80092022010c0de40378022404c2ae80e10012404420d80031ea60e4401e900f006e4034023832f07e2010c21b8eb10f220efc3bb8657202900de01e900f07220044809855d030e000c7a983bd006e3ac201ec3910022404c0c3800920220ccc028900d007a405423c87810e360a02028c00920220ccc00890130aba038420d83f1086e1e448fd8478807b0e4400890130aba03840c383c1007a100a026c141202900de01c809c8023002480880110822404a008c011202e0134001901700c2406c00080512016016c031807104e21cbc0ce8f6700224054809856500ee00da031d01700ce403c03180fc80e301448058011202a0614004901101161bc438a80be809b0134809406180a2402c13a8011202a405c0018071201e019c809818500124044045893a80b703848094051802240548098001202e001c798808d09f6406c0268051201e00248088333203236848fd8791024d0146000808d033e10ac066404da02a000c1cd803780e2403a008d017091a00dc008800708de18547984011a02e123480780092022000c0088f52806f123480780092022000c7a9839100231244430804d1ecd00268098fb3006e403400480031ea600442468491201e3d9c209839318b2013687f889880233ecc80980e1202e061c2ae81a700221c5201fc7f30f45004601b900d001246e48ec86110022403a004c037201a3ecc0018f53202a00247c580f1030222248094037800e01347984009800e3cc400490171f66140421391d1201a404c80a803707de18fc1d380031ea611ac023832b067a0d3c80787770f2211ca01bc0071e6240548098009202e3ecc2b28501084e474480683a700063d4c23588cd19560cac057900e8013404c80a85591f66061c07081a70e3a1cc401b900d00121eba01bc0e10ab2061c0d3871d0e620e9c3d74009873600248074011891a016c80b4007a026035c0018f53007e001c80a8037201a0e9c23587ab00c21b840088da8806f001c80a901300063d4c01f803720220fd420881e900f100de01b8335000e405480980031ea600fc0048075202e156420a80790ff20fbc75884ad00a20ef437a4075806e001c00180718942054201bc007202a404c0018f53007e403c1cd841300f20fd480883371f66104c0018f53007e0e6c03c83f520220fbc06b8565024e1e4c38d81a70e4a061c7c58347202d001e80980d700063d4c01f800700ea403c038900d006e3ecc0a090111ece0fd444c8cbb013101c6209807080eb035c0018f53007e0efc2468495202e3d9c02d80ef0dfe484c37b87ab0132043480683ef08ba0144612407187f60e4c03c4007a026000c7a9803f1d6231e48068071000e0fd401b901080e3404c7588c79201a035c2378009091a404480b8daf0dc2478c02dc0031ea6125404d404d8802016c966804c80b7000c815800100ae100419b83710126376c02d87cb15ea056c30785a480b71004493404d880201346b6851f098602c2026d00f00ae10040008ddb066e000c7a9839107821304758901320320dc401c80dd082602f403a803d0c5e1b443c880ed237201c40538f6709222bd201bc337009a0e441dd83c1201e3ac480980dd129e104c01e86d10f2246e41bc801100e23d9c2489017006e3eca026c33700063d4c0268009091a125480b8f670322225c37f90fd24261b5c4a78eb100a23ecc2628bef211d0136809804d1d62131402d404d81ae0134807841300063d4c01f833717e601d438786d10da61b6c8dc92130e620de400880711ece124480b80a31f1606348e6809909c60fbc9b140378aba00da051c337201e013406b80031ea600fc03a86db0e62104c36891b906f200440388f67032a024c00080a308520332051d00f0826000c7a9803f01ae01d436891b906fe12fc80c407197e643f4209887d0df23e2c80b8e47068d016e6b68f31009a0cdc807841300063d4c028836b07de016c80a8fb3211e346c239405b80063d4c0a08fb31ece423c0c1805b0db9013619b900f00063d4c1c8839b08de40540289463098a0dac7988fb302820fbc84780711ecd00261c88001009a028c004404da02e4b341c8800107de100479880ad1ece087402640ad80063d4c0c888970dfe484c8478fb2814712340e29014813721ec7b3407b8c4e1b642d2405387de0fd41b580571e61010e5778c6b0d1d002610e8eb08007361c6c2800300123cc4000805300860024798800302de) (q (ReplayFast.packedGroup 6 0x1c12059cc85008902be1758178815b14542ea40a78b161cf2051c4dd003d02761208454813702ec40d407f8136071c03f89c513a218044e9810b013a437a04dc07f138a274430089d30216026c00a8045007a27542bf865900ee4c6c3fb87f50686219425d409d834a00f428c80171395026e4e9807f00ca071c085928f13a9024e00b803c80ff274c08589d500fe023e058803c80ff274c94087f70fb21f1c32c8449130e274403cc5ff0b6901de0099280807b023c01e8aaf00ee19fc57e4077939a01dc5bc82eb1c02291c0bc8069046d00f65bc82f3007a2bf403c874b0532071c03f875919360b541108175013501fe03c874b0532071c01e8afd16f20bcc33082a703ce27340e68a470516064c30a821a80f348a401e8afd054201fc04786ab07a6077201ec08f007a2de440c881f2282326c3b98299217230640e382cd00f100f65bc87a70a622d245b4836509a200f203fcb79155e32c4110817500fe291a047cb7916ee0404009928f038e023c57e8093013743e4523409385160dcc032408f96f22ddc32c8101002619d440087730fee326c94781c705d6496460c825100f3088413b808e80ef2de403b8afd05d601e45bb81010cb2004c9479259263e071c11082770466023e11a8a4680f32de403b8afd05d612145bc807715fa0bac0bc82e31696234411240778a1e01dc16f80791ae21a145b085110a2a2da45a5807b81520a7a03cc07716f22ddc0808659002619d494780790fee071c64d823f02e901de5bc8a4700ee291c03d8aaf00ff2dd45bc880d25c61d8a03dca470d660b2c4e681dd039a357403d86eb16b101ee28d8445169501e65bc82f3155e19640098675251e4ab43fb81c70212326c01a806480ef2ddc080801321f24a3a03ac60d20e101c608980b080cf04241648062808f074c2bf860304460a6485094070ea21d2c02382070efe48a450e85b70bee17ec16a80d507f209d420e818b2409018e267824e80c312c490d405983a227ea00bc0170d62016200bc6b1002e468202ec6b90b4900e63018704802f151c03080630d6201749e389d90cd646542c192830a92017435884d30c4e03a401c8487277a25141aa801680c7151c2a484ff03d5018694c80b124da001c24382a280bb4a6435887230161016e49889050a2a437a02cc51d1625015e32992be80a731744c181d3134d014697e8a0f039a2a22027c2ad1ab501361c4866b095e0ddc28486450c9208f2021c1ed000100f637284530cce4f2497c94368073465494185830c7602e42df807a806f2cc469081c70fee326c01ac52f05c602a40bd86c88017488c00580351789002e5e5810b1796002c02281c7002203fc5644035979600441ad40318bd200b6175802c8017002c1208a6280232f2c009801f179a40b40058a63179230fc3008241170d002e4f4800b178a181c00f90e08017002c9e4803500222c5c005867f13d208c45ab85df178e1b948ca9283045600c402e915f0dd21a148e98f1724220a5c8cd87b3177500d60058011162e08c401a827d006100d60088b17001619fc56482ed040a0b3c00040318cfe194c372858325060a1c29f82b080172f3400f8bcb0062004c005902c80632f2c564803103964a0a018c9e917962f1c3e68c8280232f240ec89e88017180c5e44009940a2cd460381d91501000e00385a52506002400181c10c65000e00485a50b0e4a0c00380030402086a001c00300124f244568045250602542d286430c92001c32981bf001603144b9861b0c1a0f1a005d2830b4a19243218653037e00449e488ad008a025400180070b520d7c1a8800b001218f4325860f026a0b1c18c81ad0c360f1c3068c07060a067c1064011801216942c385a906be4a0c0038203043600444a686b305161c44018860f0196134c01a403180224a0c35989d88023001c00485a50b0e4a0c101863327920b42001c00725064f2400485a50b0e000c1018633002200c201ac63d0c9204ac89a403193b21acc1684011870a290a001c5a906be16944568045279226043078bb9183a4a0c04a85870c7a192409a8003070a08042578927085e152c00840038b524a0c2d2835f115a01149e489810c1e161c088800706a2002c00f813517723074300864922564bcc08480030bb2153a004c8ad008a4f2450d84cf279222b402280070b524a0c1af8009132e1694429860f13c6285c300885307960e144ec86930c36188c27f8133287e43a429883668017366c358800a801322b402293c913c604444f8851b0b4a285c94180950af6002450d400ba4da15bc4ec40098c1a278c30082f6800f001c2d485a5077a0d7c1e0927f001204ac3074009800e16a41e085a5077a49fc456804527920244046802118aa21d409f8326800f002c3ff80070546001c004800b0ffe013c30786c3222a0ef41e08031006a00dc35986cf0612384201bc6b3027e0d4c25340358592078a018c00700161ffca348009009e183c88a83bd080e06e401986c3000e002c3ff93c90ca60a440f580310bae0b14953403185a20c0c00a8028800f002402780070c1e1b0c311861f01d21acc1484019a75200541688028800f49b400587ff009e023c04980c3018a06cc2678031077a445430f86490c8618f434983410392425400c8006806349b430f84cf018a030c049808f0d161a4c0e484a7254e) (ReplayFast.packedGroup 6 0x2d4206ec14d160200f404e8a4d010a2d9428a80dc81c70274526828b007a02145b280f3021a2d4428a80e281e702740b58a4c813b02c40428b65007a181c0e990df0a2614445ae82f116dd021604e8a4d016200f40e9860717060a648a0876f21be03cc00f892d010903ce04e8a4d016200f40e9860721be0a648a0876f0e9648a45c180f3010b021403f40f3813a293447880f3089a15142a18b7f0c8e0b942f740f38c421504092409d813a2d4434282e3016203cc01e860501c7038c86f40f396a2188428c838116dd0276478873f2266065c27f809c81c7074403f40d7a34a1bec5be85da818b0d6c00f80e2818712dc06b40bb81a21c7a041c0f3167501762d9829880af0bf438f40438afa1604608402984a6019200cc2e101f225f2000c8d7017a006418182d10406000400a809500860b8c135802920ce03142d89069045e10b427f8259209e071c1088134803304dc058400f817a235c32980bb0032030c065819d033e1534922800f00ae020c00a826b05a207fc0009067018a160c02e823c818b1b3c04a85b120d1020e32980832752160c10040578d56199c90d916f09121f2402b84da803302ec00b80190b061ec42a78685022d006605d80bd11ae031400c85a50b0a02f446b80fb002a0c0c001820105a23f0c01440fb817a02ec46b8201060a4ea200cc0bb017a235c0e380c5003204cc10083052752005200cc01711ae02ec05e80c50032041c2a74019a29e10ac6e38018818b1aac333921b0cfa080424887c9060a0b1a05dc01701f602ec06180c50a9e148c17a40fb91ae488c07d82d10a6a02c207dd2230162133c3778007025603ec0a94135935a2704a1d8a1a826702544c08973119601d632f8074820f1a141048106824f049c5189223163e2c84099801f00722c72093d223163e2c840938b1b026a071c4da85dd251d04d6099800b164204d42998b150d0a488c58f8139163208240224139824e2c749118b1f0266007c58d92d125921fda09ad223163e2c840938b1b136a177461d906a826726d494c8b1f002e2c64093821f1635049e09a8b1f024e005c58c8b1d002a042c05387f70f8e04cc9454135824e137c3724127963a007c0938a31026a437c30085ff160a090458c4135838e4a0c624413383a226d2093c60321be071c0e992831631039e0da80e71bb616a2082d269014d036e1ab81d481af12e400540c181ae4652053c0a7002619e425887dc814f44cc00986790962030432d92810ce24e5c2e38131071243c405392a708a6036c92b80c32596041203bc07707a9047e03b8da2823b049427d8624823708f42c181de822f114c02b4061822e2fe403093c916cd045e085811b17da045c53c8671127a005c0388be7003e2f0c25a8fa10c062fda08dc11701ca29e208bc11717da090408b8bed008a071c8999311173620745fb4117822e046a030c06113fa488c5fc85e70cf21fdc3e3811f17da074408e411fa4460e44058411da5162fda030c06117f212dc08dd1331785045e4fe811703a22fe42f1811b0d7e50d45f3411b96ce12dc9044117a7922d9c4fe85e503a229045fb411182160ab2086c017111d03f600f90de81ef005c0ee404780ee011a078ce8928ae20bc30f40ed821200d2045c109122902261758236810f0a2c0b540858ace2c0203bcd4500ee0214076830b022e005203bc10d010a03b4185801500ee021c04480fd12f101de04280ed0616005408580f10fb649cc03b80c10cf2257432d8845011612c4042921d105223d425b892881e30214076830b002a03c44228087011203dc045895d01fb01dc07e87f681174a0c042810b011602248dd811f209903de04280ed06160054078884501ee257408887f700ed04460768087011203f664d891c81ef0214338842081e3022c04485810bfa17ec4ae86030c0221dc120890e81db02146a280f7021603b40889279112103b6042810b01fa3514078800d01da045e03b897881fb03dc04280f101fa0034448865d1a8a1b0207ec0fd022302146a2807701ee257207ec1d1010a351403b885481ef351404280fd02164a0c07b40fd838e021c04490a081ef19d432d884481e3021400a80f1002e22ec04288c319de1f6c9398077119d03c645b8d45010a042c33c84b5226622ba076d28b1aee33ba042d22301e2021439c874f002e03b2042d22301fa21cc07880f71192021400b895922fe214207ed2231a1e1d943bf80fd1216090407640fda44603c468792292266248c28d88070c0a03f2078d223022221cc4a58087011234ec0848d9101e104469118087011242840e68850820f176402440f1921614640788cf881ef03dc08384c92009041e4b8810712b204366778d110fbd041e00b80f681fb005c4ac40f79bda25fc07b80fd1bda24dc043808b0f6a13da07ecded129503de07b82e10d5e194448140f78d0a148c4b88d0f0eca1dfc677855f12b103d6899801e81e318044b840ed92b233bc4b840eb917e154c93140e58582085400a404390a6010c45040e195d22ffc5f5829d182903763028236814727ec13c89f080b7028c0108045038e4a2432d805a81af0d7c1a885d10ca60e242c180a7047903568ea832881a7146c0e88605069606c2068c5c925ae18145d040c1802619d205fc65d24e61b0205cd0dd21be1a2413b81c70ece08fc12c40b58bfe)))) (q (q (ReplayFast.packedGroup 6 0x3401e800b15d6300450790bb0fee45043a3803d141e30042f384b90cba01940e38c9c801700f400c91330186001401e80191a421fd485f87f70f3600a400686b3006a02dc5ce800b09d60082014c0a90a6e095200cc10b003201ec16f8041021232cc01481f08083042c9568019801a0014609852922021ad416f828b004a1fcc451802101360064912811d07b6058c5d64035800a0b84359828b048a240c010d2230041008e17580b8804301840278041002a010401081d700ae008430180410072008c00b80b1003e01c4621857900b5008e010805704460104009804f24b22c92010c02300420b8c02080a70fee326c8a0804f05320a6c0e381091b22011459280350a520272011c0570bfe010432c80a70fee1f643e38013004201e4027810500460bf4178934680470104082850f00420b8c05387f71936450404e4021809e28cc02b8041014e1fd485f8013190200b4931860b0c1a29cc011855b117e00843cf80b0804701045378017004629c202bc0570082029c4008773009e2ca453a856713f1015e89980568103116401e405781020b8c02080a70fee326c8a0804f053604246c88085020a015c287809c810b013c0208085164a18145834085814e1fdc64d91410cb20bac04e869308490206020805f814e1fdc1208059808a071c90b404f8082013c00680a70fee1f1c009805900ca071c9458b972266092c5df405980b20104027800d014e1fdc3ec87c70026018432c8079175227e202cc041009e00340308023814e1fdc3e380130b1e4d049458022809f013c020806102164a3c0e38065115a02c2027c04100c20b84027852900b2042c94087f711460b94130405994e227dc020805900c1013e4fb804100c2013c5388059839a042c947404f80c200d6020810b17d24a04956928f0fee04240e38c9b006a2e541c6804b8c021c7a023d2810fee326c956891f05b501060238beb00b22fd40238beb00822e6423091331781011e0208b99008e18045fa4047808e010400b88d726a62cac11b82eb00c1011e020801726a6213c023815d0129011e53b8041002e4d4c42780610ef62fd2020c93900c201045f5801701620904089842117ea29dc00f80950c061dea020c041008e021c53b404780822fd449a857f0d66074c023818924ea076a020c06116560bac020817914ed01060308b2b05d638044fd403b869200f2019c8010ee61fdc64d8ed71832012ca28402b821602cc72d8360804729d40eb8be880431a1c05a933e803b218c5d6928b176d001608c801d00560b2400e8de700260014329865103ba013a00ec653000a0774328801d1bce04446ad401d800a00ac14783750c6a00743d880cd025e05fc32981dd0d2e1a6434886550c6e0c644b2885d003e00f4010810b018635e46788e3d1a9637e402980510faa12040a582f90862008c62f80ef01b2047a010c653000a077432882ad004235bc01e83b7076630cc0a58d72805700ac00280a50ca20b4432981dd1ab6025c029830700a20bbc6e7402b814a0a8400e86530c6e001437d929103ba0a445be84ef019e04c4331870b007a00ac60f8c33185e309c62980410faa060c219872b013100ae0028b7d0df613bc31b801d02621c2c015803d0ca6077415082770ca200cc6918d3f055a025c1da831500a100ce31b801d0e1600f432981dd252219540198d6f18e633241da83ab17ca35cc6b186ff02920da49098ca107de423a019c637003a1c2c01e866316fa1bec32986310ca2195415680c307d204540a48e2d09560eac4028e06805700f432986990caa377462083ab073e374c6ea8369066a09b2010c6530ca20c0200ec653000a0074048808d004238646bc8dbb192608e4151887110f221bc3068e44803b0074019803b09de112c0158376807700740a08033003a03a448d403381961a444ec402b885a048200ec01d000a194c3288655005600cc18581dd00be00f40638c5f041635e401d82ad00a200344f584b71a96205418f405f80661a5ca0e84cf0ca600140ee802b06ea0c2c00e86310c6e16b4270817f025e053c89a81090a62153409083cd0c160d0c02f808118be38cc1058e3d05d2352a040c6530caa0abc15e81f480bf194c0ee86510caa0ab40518c331aa2084c6bc40338056001432986510caa07743a182d1018e356c33184cf055a0af43fd402b800a18e400e93a928b20b24948865303ba04c415086910c6e187c01583d925e900ae3298651099e05240638d9d18be32f46bc8c9319e203bc02f401d800a00ac0428201003a00cc26786530d22194432a803d018e0dbc7068c5f0e020e6470d402b8c6218dc10080e9003a00ac0408205052204c43ae82ab0b2102160028697040a354c32a801f12120acc32982c9029e4a440428109228e296c8954085a5221a5c34c863702624bd409180d680ff1a1434580f080d314cc22188dc807b488c042808f007a024c2c7835b014e1fdc38f845100d100f604280f300fe00f2079c017011f023c042835b014e49cc07980f50e06059c07dc35b01f3185c05340f3810a0d6c05387f70b1e01a407a871e80ff25b403f40dd888614cc2e5831c813b0bac2934085813a2934042800102010216058808516ca00f406e8b6f0a22107c04e8a4d17060b8c29783e51602038e359828b0f09037604e8a4d01c62c040a680dd02f2) (q (ReplayFast.packedGroup 6 0xac01a40338032002c01482e301521b24297819308fe4a4c0b8829327510066014800d02160064019803706ae02a46c8852f0326103408480150686029c3fb879b22462c6416c8bd4806f00cc00c802900ca005405387f5217e00ac3fb800d006b00d459d804b161500d605387f7001a1c7c09d80a70fee326c8a082e302160bac8ed80210a460272015c00d0d0e00aa019c0190052042c0068c0125021fdc3fa8801193642fc3b9803300ca00c4597809b003d00ce00680a906e6064c13b81e08063003460086590216034494440198052028c00c401d82164a3c00e4019838e0b8c006810b002a1acc899828b00c607cc03c801f0042006423a865d064a01f433a82e5010d006600a9133003e071c006810b00321fdc3fa87c7217e0f4403186b303e6042c00e803501a100a60038033003e00a400a80a70fee00c438f40298066007c0ea86b300f2008401480a7020a1fdc40191410f361d6c14c858900a212d406e4029801a042c062884b005203fc17991db0fa900ce019800b01b60052019c52d001a001c05387f70fea49cc8a090bf0b1200cc0ea86b305c20d5c496805721b20084636936705362a245428109048a34741ca918b063617a42e94033814e1fdc8a085890fea42fc003803306ae00f425c8037006320f405387f719364504006936715122a140189450806f00340858007006e2cfc04b928e806f003445f8c1303b22a22019c00d14b61c7c015c519265e03ac58540078056154400680072266007c4f58a0f096a3d7c69081090fee1e6c3ad80330a5e00dc06e899100420e2c3428099137500ce003800d2266283c01589eb096a2cc40e38551003e3ef469089dd00ca180401989ba800f13a4003401390221ba482a860e800f19c40588045038e00ac2a89133003e19c401c84b1096a27cc86f928f0e9a004c46b800705a2010441c86ee8083043c0958152807301140e3810b241100ae02e800d005600e402389bb0d6200340208a0e808f003401c802b0a52017400982e111ae283c4c88047141500e600b802b80ba029c3fb9141001a27fc04989b90166263c02c8299038e00ac00f8a07007200ca02cc00d13fe017405380590fed02ce00689ff00be0172052d0cd0089024e46b8a03140e00344ff805d014e1fdc8a0898f053200e40e38317003d017600a809300ba263c4d28a0705e602fc3b185ef1405017600b805c8127235c00a405d8016068c0ea40118d620102006d13306b6029405387f70f36017433880b5007a024c010843f024e00340618011016631fc5c840b3814e258c3fb400d814a029c3fb879b016a00f40498021087e049c006805d05c6326c8a092730a5201ac04e8b90812702d402e858f016612ec0e880928167017405980a70fee1f1c0098b630ce2003417180250022029c3fb8963171902ce006805d05c6009405a803d0186029c3fb87c700263ccc2ba80b2816b1afc00f801300ba02d4816872713e60bec4f240b58bfe181402e80b3976e2ea44f040a580ba0194051c1c701274a1c053405d81f60032020c0a710021dcc60c9275005900360208093001a029c3fb914100b9014e03c8020808301040108093001a029c3fb85ff228249cc2c780530126003400980a70fee1f1c94581c700ca2d8c1a1852f08160b8435980572696324447f9149084e32342c8848103f10106020809281373fcc93181590a62139c2b080208127026c8a0835b0026029c3fa913301ca028c04985ff15260a6492a8032812744cc04d80e50e3e007c1ad8013014e1fd405191410f8e024c14d8a9314da11b45b140a3922228fc51d81270e3e19641ae40938026024a04dc7f7014e0d6a049c2eb205a3a3c2879416812300840539273147204141fe851312da275a043d1db01761fda03ec0ff15d5018e14592468087010c2948087167a30540498ae905e60b8413088191846010c04387e71679010e04880a30042021c59e82c90262010c01e8bff182a0b848998bd30ad21efc62d8bab02124e240b64043810e2cf44ad84cf01220b2402181fd00fa16aa021cc15258e02540438b3d01220b24051802122662f4c031844302120a6c3a580430df9024660a8ae905e619845ff8087167a0104899802101c22f4c03489b71032326c16a85ed1821021e043830b081e305404880a4810f0c2c20780a3004214a4043809b0a2a144c5d58bd302f2251408485a70491021e185840f010e0c2c20780a5814a2a1a051c52300822cf405180b31756103c04d91330a362f4a059c041167a30542078179150e010459e82eb014b380450640a39912010459e8685182a0184048409ba1ba437c403868924521d5416a852704660b8c543409985c2015e359805681272cf40718b3d00e2169c15281dd04e5024617582e32266007c057888f0171023e221851707ed02363428060810f05e4086408595e20bcc60e407b85320a6c0e380ec800b001408d403f800a00fa03cc005016d0096002802480e7001415d4071800a04b2030c0050fe5016e00284f080af001434e405398da1622027c5770017002c00a4041800a050a00ccd2104bd002e8998005003214bc29b82e10016003401e81dd0d661a74481810b052e13b401081f700e6014c02884430a2612dc9408d1f1fd61b543fb8cfd0eb6056427c85eb035100a6575805101fd00660ea800b8032) (ReplayFast.packedGroup 6 0x8c015400f802e001c35f803a8013002c0078009000e00ec35f800b003e004a004c0170011003e28b834321be071c2d4808e8017007403b801d00220004042860100ce003c00580488023235c00e8011008e00aa008c011003a011c02f4011803a0044023809300a10046042801105d6011c0294011888602540489283232a071c1a18011245609e40ac81091075007600e80070bfe000200ec01d00430d640379114803b00c40108241003a00b2018c241003a00ca010c359084200042d48091038e01d200dc1d3280e0002008c01b008e14bc00d80530056004429782eb004214b402f84430a520144033868d01620254048803100ed006e01f80210a1e201c3d68035003602b4000401b807e14b401a8021024e00a4175801a807f143c3448773100e48a429780530056143c86f869b28a23064011823300b9006e287920f0c56006a01ac529004200fc299850f0a5e014402388072452018c175869b05aa437405c90df046600d201fc0210a5e00ac01f800700d6448492a8038807f14bc015803f008f1804000403f8a1e00be86f81c70005006e8698000802314bc00380830a1e001c86f808f03a2021c11b80188007000c058400591fe001417081090a5205dc9a581990de500169a581090a520b840bb86b5008e0ca424883df11ae1ea4025805b007e005c88081ef005e006c08180ab22d20a8416580d5098e01cc002808f0021012e1428b5b0c49011e880833e808b074400340218a460082020c685004100f635886248063030409b401d8c060002009c7d521bd004601e836900fe3d947ee8fc91d421b7c7d5400d83a20062000d1330026013c00e80410002008400880450062020403b852105d602c42108359102222b4048840d0b0e015432f840715ea14c4353881f0ee60032022c01100020084009804f003a010429182e3020e0f940424043811a0082006c5670019004600880310026013c00e82eb0026013c700800c8023012c00e8013009e0bac0bc80590a3608da000c04b008600042898013009e00740088031100e48a417590df0f2a4372008c01d09c601e42898013009e4f0c0ac82eb0026013c022823b0fde44ac02c8109002205cc2b2846b2705000600e84e3008601e4022804b0886004c0278001010202141ff8fdf28ae3a241e7910f0f4a4644953878b235a011a000c069017a007402180450096110c009804f0082000400782eb01621bbc094801b012a013404840958cbe209414a881880d3007402180450096004c027807701621084408809105d615ec32f80688087010c04a8017010102560258513008600c400b934f000d010e02585130026013c00e82eb05c614a402188070d1248a43aa852680870074009804f05d605e40494007800e010a049c0070219002600380088123001c04a408f800e0ab2043c00701910216003888e80db001c0364083800e0862040c007191101fe003834480fb001c135407b800e48d203cc007234d01de003937080cf001c4864065800e2602031c0071669017e0038b8e80bb001c52e4059800e2ed2029c007162101460038ba2809f001c5a2404b800e2f6a023c00715e101160038c068083001c4b94039800e286a01bc00714d500d60038a808067001c51e4031800e2a42016c007152900ae0038bb88053001c5ef4025800e265a00ec0071839006600389c0802b001c4f8401391ae001c54880130086074c64486b3002a301c03c80210a22437a00ac007002a0b8454880130086074c64489730a520a649158751048e05643b4827702ee042400e8bb50032285a00ec7a90d66446c08e4019800e034c8b9808117b5005600380850d660072009c017000e004c07a86b30162203c9b880672255004e0038c0715e2001c60e86b3016201e4407802126e20a72008c007180e307401091a7011d00360038a1680172bd401040078026002c0038165009d001e00580070026013c05087fe800f001c00980110016165402740078026003400f80110216001c46b86b3002a006401280290c0606ba014c01f270a042c94493730c12220c56040258216009454988831451009600f87890d52297a00cc01914ce2a2c52c8a8f19ce014a00cc01f021606bc3b8824c802b4e149d0837a8027002c00886b3014e1fdc8a086710162203c0524011801619c40588015014e1fdc8a080110032029400988ac8033002c02f8014802319c40588015014e1fdc8a081b30149003600b800b8022235c0ea80110032235c00586b10216001c0928531001a3a3c00ec2e51091003605387f7228200349b38a888023002c00c80070022018403f800d0032002c00e800700220b8c05387f7193645042948025027602740414025801a008405387f5217e1fdc64d92730e3e28e40488b0b01362eb2008c00d014e1fdc8a080290022009200ec00d000e00643428061003a0b8401484e30016029c40087730fea42fc3fb91410aa200340128c19005a3b5c931856704f609fc211818710d201da014cc131512076459f4025801a4d9c51b401d804a0062005c0190016096c00a401980520b8c00680190016029c3fb9141193600746008299038e01ec01880650a1e0274597401d8032002c05387f5217e1fdc0148033038e038c00e80f9001500763e3801d00561c7a019c0190016029c3fa90bf0fee00a4006803300ca))) (q (ReplayFast.packedGroup 4 0x39c0458c94801b000c00488d701ee007a001c0030012235c00740038006007c00590de8007000c0048017008a357403840038006002446b800b011e03f400488d7011e235c012802704ee062400040098012003400f80118016437c007c1c70006023a006c00b001a002400f82e30112019486f80b9038e0b9403e8087008a02f405885a5250614d4100809f0ddd00260068009001e005401b400f801200a4006807b0021002600680090016003c3a58755228242fc3b78017000e311c34485130082018400982eb183209dc00d805d024a118c01e4013802e001c00d802c801f005c0039255007200340058017000e49542a8829903a6004c34485130082018400740138ee61d9c76b8c191fe6514406f818104c60a0c3a481a6801f311c228805c801b049c004800f002e001c00685130082018400d8032801b003c00586890eaa005c006400f8016007c3448755001e0036003800d0531003e005801f005d002600480190066049c005800f0fe2007c0098052803300240938343001600643a887550efe311c3448053003e324400b83cf000e1e0c0004019a6ce0062004c00900520bac00a8011006d005601482eb001602bc11b805f003e145402140119c020052004c00b00120b8c007801f0fe20044009c3430696001c1eb85a88023) (q (ReplayFast.packedGroup 1 0x14a4000805704ca052465140018012000412d80170012235c0478007000a01b499b4003801a000c0e380090d66235c00582e103ba1ba401083230652) (ReplayFast.packedGroup 0 0x488c89980010012007c46b80108003005c00488d700060774047800505c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38338 : (runProg 6 (evenMask 217) (s38338,get4 s38338 0) p38338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h76 h78 h80 h84 h87 h90 h93 h104 h107 h116 h117 h118 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s38338 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,Z7575,(R u1 Z4 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5173 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1957,(R Z5842 u127 127),Z1957,Z1957⟩,⟨(R u62 Z2780 62),Z6604,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z190 u84 84),Z4326,(R (R Z7766 u28 28) u116 116),(R Z190 u84 84)⟩,⟨Z1203,Z5296,Z1203,Z1203⟩,⟨Z2183,Z6070,Z2183,Z2183⟩,⟨(R Z3121 u116 116),Z6772,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4530,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5596,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2336,Z6244,Z2336,Z2336⟩,⟨Z3425,Z6859,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R Z4732 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1791 u43 43),(R (R Z5704 u117 117) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z7281 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3927,(R Z7600 u104 104),(R u65 Z24 65)⟩,⟨Z1023,Z5211,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5956,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6656 u104 104),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z288 78),Z4364,(R Z7823 u104 104),(R u78 Z288 78)⟩,⟨Z1341,Z5437,Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z6114,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3231,Z6798,Z3231,Z3231⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4582,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1654,(R Z5616 u127 127),Z1654,Z1654⟩,⟨(R u126 Z2382 126),Z6292,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,(R Z6883 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z754 u80 80),(R Z5092 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1826,(R Z5734 u117 117),Z1826,Z1826⟩,⟨Z2596,Z6448,Z2596,Z2596⟩,⟨Z3713,(R Z7378 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4167 u84 84),(R Z7646 u28 28),(R u1 Z41 1)⟩,⟨Z1089,Z5247,Z1089,Z1089⟩,⟨Z2083,(R Z5990 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R Z6704 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4453 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,(R Z5460 u117 117),Z1390,Z1390⟩,⟨(R u107 Z2270 107),Z6170,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3323,Z6817,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z581 76),Z4652,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1704 65),Z5645,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2428 107),(R (R Z6332 u80 80) u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3534,(R Z7004 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),(R Z5125 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z5766,Z1859,Z1859⟩,⟨Z2656,Z6500,Z2656,Z2656⟩,⟨Z3760,(R (R Z7477 u80 80) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4216,(R (R Z7736 u28 28) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u118 118),Z5269,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2141,(R Z6024 u116 116),Z2141,Z2141⟩,⟨(R u57 Z3031 57),Z6752,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4494,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5490 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u76 Z2288 76),Z6204,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3375,(R Z6842 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z626 78),(R Z4695 u117 117),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1755,Z5681,Z1755,Z1755⟩,⟨Z2467,Z6368,Z2467,Z2467⟩,⟨Z3591,Z7181,Z3591,Z3591⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5144 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1899,Z5817,Z1899,Z1899⟩,⟨Z2680,(R Z6554 u28 28),Z2680,Z2680⟩,⟨Z3823,(R Z7520 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R Z7586 u116 116),(R u1 Z12 1)⟩,⟨Z971,(R Z5178 u84 84),Z971,Z971⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5849 u117 117) u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u62 Z2792 62),Z6618,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4340,(R Z7780 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R Z5302 u127 127),Z1222,Z1222⟩,⟨(R u107 Z2216 107),(R Z6082 u104 104),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6777 u116 116),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z440,Z4546,Z440,Z440⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5601,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2345,(R Z6254 u28 28),Z2345,Z2345⟩,⟨Z3441,Z6865,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R Z5062 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1799 107),Z5711,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2547 121),Z6416,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z7320,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3966,(R Z7613 u104 104),(R u65 Z28 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5218 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2019 71),Z5964,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R Z6668 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z293 78),Z4424,(R Z7828 u116 116),(R u78 Z293 78)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5444,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u107 Z2238 107),Z6122,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6804 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4587 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1658 u80 80),(R Z5628 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6300 u80 80),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3505,(R (R Z6944 u80 80) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R Z781 u12 12) u14 14),(R Z5097 u84 84),(R (R Z781 u12 12) u14 14),(R (R Z781 u12 12) u14 14)⟩,⟨Z1830,(R Z5739 u117 117),Z1830,Z1830⟩,⟨(R (R Z2612 u116 116) u118 118),Z6460,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3729,(R Z7399 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4173 u84 84) u117 117),(R Z7668 u104 104),(R u1 Z45 1)⟩,⟨Z1103,Z5253,Z1103,Z1103⟩,⟨(R Z2105 u43 43),Z5998,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2961 121),Z6714,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4463,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u76 Z1426 76),Z5466,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2274 107),Z6178,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3331,Z6822,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z588 76),Z4666,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1726,(R Z5652 u127 127),Z1726,Z1726⟩,⟨(R u107 Z2434 107),(R Z6340 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3548,(R Z7025 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u26 Z866 26),(R Z5130 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1868 u116 116),(R Z5770 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2660 u116 116),(R Z6516 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3778,Z7493,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4229,(R Z7740 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5273 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2149,Z6034,Z2149,Z2149⟩,⟨(R u121 Z3048 121),Z6757,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4500 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u29 Z1555 29),Z5497,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2302,(R Z6216 u104 104),Z2302,Z2302⟩,⟨Z3382,(R (R Z6846 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z683 78),Z4704,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1759,Z5687,Z1759,Z1759⟩,⟨(R Z2477 u64 64),Z6376,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3610,Z7231,Z3610,Z3610⟩⟩,⟨⟨Z919,(R Z5150 u84 84),Z919,Z919⟩,⟨(R Z1921 u117 117),(R Z5824 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2723,Z6570,Z2723,Z2723⟩,⟨Z3833,Z7535,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R Z7591 u28 28),(R u1 Z16 1)⟩,⟨Z977,(R (R Z5183 u84 84) u117 117),Z977,Z977⟩,⟨(R u7 Z1981 7),(R Z5858 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2839,Z6632,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4347,(R Z7801 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5308 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u107 Z2222 107),Z6092,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3200 126),(R Z6786 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4552 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5606,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),Z6264,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3447,(R Z6872 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R Z5067 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z5716 u127 127),Z1818,Z1818⟩,⟨Z2564,Z6424,Z2564,Z2564⟩,⟨Z3691,Z7326,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),Z7622,(R u65 Z32 65)⟩,⟨Z1076,Z5237,Z1076,Z1076⟩,⟨Z2035,(R Z5972 u80 80),Z2035,Z2035⟩,⟨(R u121 Z2949 121),(R Z6680 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4432,(R Z7842 u116 116),(R u7 Z309 7)⟩,⟨Z1373,(R Z5450 u117 117),Z1373,Z1373⟩,⟨Z2242,Z6136,Z2242,Z2242⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6808 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4632,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u1 Z1668 1),Z5633,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2401,(R (R Z6310 u28 28) u80 80),Z2401,Z2401⟩,⟨Z3519,(R Z6961 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R Z5115 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,Z5745,Z1834,Z1834⟩,⟨Z2620,Z6472,Z2620,Z2620⟩,⟨Z3737,(R (R Z7409 u80 80) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4183 u84 84),(R Z7693 u28 28),(R u65 Z65 65)⟩,⟨Z1113,Z5258,Z1113,Z1113⟩,⟨(R u121 Z2119 121),Z6008,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6722,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4470,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5471,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6186,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3351,(R Z6829 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4674,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1741,Z5661,Z1741,Z1741⟩,⟨Z2454,Z6350,Z2454,Z2454⟩,⟨Z3568,(R (R Z7080 u80 80) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5134 u84 84) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1879,(R Z5775 u117 117),Z1879,Z1879⟩,⟨(R Z2664 u116 116),(R Z6536 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3787,(R Z7499 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z141,(R Z4240 u117 117),(R Z7750 u28 28),Z141⟩,⟨(R u7 Z1146 7),Z5286,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u58 58),(R Z6044 u80 80),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3071,Z6761,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4508,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u29 Z1564 29),(R Z5504 u117 117),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2313,(R Z6226 u116 116),Z2313,Z2313⟩,⟨Z3388,(R Z6851 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z696 78),(R Z4715 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1763,(R Z5692 u127 127),Z1763,Z1763⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6384 u104 104),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3616,(R Z7250 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z935,(R Z5155 u84 84),Z935,Z935⟩,⟨Z1925,Z5830,Z1925,Z1925⟩,⟨Z2735,(R Z6584 u104 104),Z2735,Z2735⟩,⟨Z3841,(R (R Z7559 u104 104) u116 116),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R (R Z7595 u28 28) u116 116),(R u65 Z20 65)⟩,⟨Z986,(R (R (R Z5189 u84 84) u117 117) u127 127),Z986,Z986⟩,⟨(R u7 Z1990 7),(R (R Z5865 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2857 120),Z6644,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4354 u117 117),Z7812,(R Z269 u14 14)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5432,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),Z6104,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3206 126),Z6794,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4566,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1637,Z5611,Z1637,Z1637⟩,⟨(R u62 Z2362 62),Z6278,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3471,Z6878,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5072 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z5730,Z1822,Z1822⟩,⟨(R Z2581 u58 58),Z6438,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3706,(R Z7355 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4152 u84 84),(R Z7632 u116 116),(R u1 Z37 1)⟩,⟨Z1082,Z5242,Z1082,Z1082⟩,⟨(R Z2053 u56 56),Z5980,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2953 121),Z6690,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4444,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1379,Z5456,Z1379,Z1379⟩,⟨Z2259,Z6154,Z2259,Z2259⟩,⟨Z3318,(R Z6813 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z574 76),Z4644,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1694 65),Z5638,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u43 43),(R Z6318 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3527,(R Z6992 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),(R Z5120 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,(R Z5752 u127 127),Z1838,Z1838⟩,⟨Z2637,Z6484,Z2637,Z2637⟩,⟨Z3753,(R (R Z7444 u28 28) u80 80),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4196,(R (R Z7725 u104 104) u116 116),(R u65 Z69 65)⟩,⟨(R Z1124 u118 118),Z5263,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2126 121),Z6016,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z6741,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4484,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5486,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2282,(R Z6196 u28 28),Z2282,Z2282⟩,⟨Z3357,(R Z6837 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z599,Z4687,Z599,Z599⟩,⟨Z1750,Z5666,Z1750,Z1750⟩,⟨Z2459,Z6360,Z2459,Z2459⟩,⟨Z3574,(R Z7161 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z909,(R Z5140 u84 84),Z909,Z909⟩,⟨Z1894,(R Z5782 u127 127),Z1894,Z1894⟩,⟨Z2670,(R Z6546 u28 28),Z2670,Z2670⟩,⟨Z3803,Z7506,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4252 u127 127),(R (R Z7757 u28 28) u116 116),(R Z165 u12 12)⟩,⟨Z1184,(R Z5291 u127 127),Z1184,Z1184⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6767,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4516,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1571,Z5590,Z1571,Z1571⟩,⟨(R Z2320 u61 61),(R Z6236 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3415,Z6855,Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z4719 u117 117) u127 127),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1787 u43 43),(R Z5697 u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6394 u116 116),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3641,(R Z7260 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z942,(R (R Z5168 u84 84) u117 117),Z942,Z942⟩,⟨Z1931,(R Z5837 u127 127),Z1931,Z1931⟩,⟨(R Z2743 u61 61),(R Z6594 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3860,(R Z7566 u116 116),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R Z7578 u28 28),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z5174 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,Z5845,Z1968,Z1968⟩,⟨(R u62 Z2781 62),(R Z6610 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z194,Z4328,(R (R Z7768 u28 28) u116 116),Z194⟩,⟨(R Z1205 u56 56),(R Z5297 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2185,Z6076,Z2185,Z2185⟩,⟨(R Z3123 u116 116),Z6773,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4534,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5597 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2339,Z6246,Z2339,Z2339⟩,⟨Z3427,(R Z6861 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R Z5058 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1793 107),(R Z5707 u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2535 121),Z6408,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,(R (R Z7285 u104 104) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3931,Z7602,(R u65 Z25 65)⟩,⟨(R u29 Z1032 29),Z5212,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u7 Z1997 7),Z5958,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6660,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z289,(R Z4366 u127 127),(R Z7824 u104 104),Z289⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨(R u107 Z2234 107),Z6116,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6799,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4583,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1655 u80 80),Z5625,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6294 u80 80),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3498,Z6910,Z3498,Z3498⟩⟩,⟨⟨Z778,(R Z5094 u84 84),Z778,Z778⟩,⟨Z1827,Z5736,Z1827,Z1827⟩,⟨(R (R Z2607 u116 116) u118 118),Z6452,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3715,(R Z7381 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4168 u84 84),(R Z7648 u28 28),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),Z5248,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5992 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),Z6708,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4455 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1391,Z5462,Z1391,Z1391⟩,⟨(R u107 Z2271 107),Z6172,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3326,(R Z6819 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z582 76),Z4654,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1712,(R Z5646 u127 127),Z1712,Z1712⟩,⟨Z2429,(R Z6334 u80 80),Z2429,Z2429⟩,⟨Z3545,Z7012,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5126 u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5767 u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2657,Z6502,Z2657,Z2657⟩,⟨Z3762,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,(R Z7737 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2143,Z6026,Z2143,Z2143⟩,⟨(R u57 Z3033 57),(R Z6754 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4495,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5492,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2295,Z6208,Z2295,Z2295⟩,⟨Z3376,(R (R Z6843 u28 28) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z629 78),(R Z4696 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1756,(R Z5683 u117 117),Z1756,Z1756⟩,⟨Z2469,Z6370,Z2469,Z2469⟩,⟨Z3593,Z7185,Z3593,Z3593⟩⟩,⟨⟨(R Z915 u90 90),(R Z5146 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1902,(R Z5819 u117 117),Z1902,Z1902⟩,⟨Z2681,(R Z6558 u28 28),Z2681,Z2681⟩,⟨Z3824,(R Z7522 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z7588 u28 28),(R u1 Z13 1)⟩,⟨Z973,(R (R Z5179 u84 84) u117 117),Z973,Z973⟩,⟨(R Z1975 u118 118),(R Z5852 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2825,Z6620,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4342,(R (R Z7789 u104 104) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5303 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2217 107),(R Z6084 u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3195 126),(R Z6779 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u26 Z460 26),Z4547,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1606,Z5602,Z1606,Z1606⟩,⟨Z2346,(R Z6256 u28 28),Z2346,Z2346⟩,⟨Z3443,Z6866,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R Z5063 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1805 107),Z5712,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2548 121),Z6418,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R Z7322 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4124 u84 84),Z7614,(R u65 Z29 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5221 u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2021 71),Z5966,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z6672,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,Z4428,(R Z7830 u116 116),Z296⟩,⟨(R (R Z1365 u25 25) u28 28),Z5446,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u107 Z2239 107),Z6124,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6805,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4622,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1659,Z5630,Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R Z6302 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3509,Z6950,Z3509,Z3509⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5098 u84 84) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1831,Z5741,Z1831,Z1831⟩,⟨Z2613,Z6462,Z2613,Z2613⟩,⟨Z3732,(R Z7403 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4175 u84 84) u117 117),(R Z7671 u116 116),(R u65 Z62 65)⟩,⟨Z1104,(R Z5254 u117 117),Z1104,Z1104⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6000,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2962 121),Z6715,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4464,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,Z5467,Z1427,Z1427⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6180,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3333,Z6823,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z592 76),Z4667,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1729,Z5657,Z1729,Z1729⟩,⟨(R u107 Z2438 107),(R (R Z6342 u80 80) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3563,(R (R Z7029 u104 104) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u26 Z873 26),(R Z5131 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5772,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2661 u116 116),Z6524,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3780,Z7494,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4230,(R Z7741 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),Z5275,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6758,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4505,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u29 Z1557 29),(R Z5498 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2304,Z6218,Z2304,Z2304⟩,⟨Z3384,Z6848,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z684 78),(R Z4706 u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1760,Z5688,Z1760,Z1760⟩,⟨Z2481,Z6378,Z2481,Z2481⟩,⟨Z3613,(R Z7236 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z922,(R Z5151 u84 84),Z922,Z922⟩,⟨(R Z1922 u117 117),Z5826,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2725,Z6572,Z2725,Z2725⟩,⟨Z3835,(R Z7547 u104 104),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R (R Z7592 u28 28) u104 104),(R u1 Z17 1)⟩,⟨Z980,(R Z5185 u84 84),Z980,Z980⟩,⟨(R u7 Z1984 7),(R (R Z5859 u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2843,(R Z6634 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4350,(R Z7803 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5309 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2223 107),(R Z6094 u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3202 126),(R (R Z6788 u80 80) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4560,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5607 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),Z6268,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3449,(R Z6874 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),(R Z5068 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,Z5725,Z1819,Z1819⟩,⟨Z2566,Z6428,Z2566,Z2566⟩,⟨Z3692,Z7329,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4144 u84 84),(R (R Z7625 u104 104) u116 116),(R u65 Z33 65)⟩,⟨Z1077,Z5239,Z1077,Z1077⟩,⟨Z2041,Z5974,Z2041,Z2041⟩,⟨(R u121 Z2950 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4440,(R (R Z7844 u104 104) u116 116),(R u7 Z314 7)⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨Z2253,Z6144,Z2253,Z2253⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6809,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4636 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u1 Z1672 1),(R Z5634 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,(R (R Z6312 u28 28) u80 80),Z2404,Z2404⟩,⟨Z3521,Z6964,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R Z5116 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1835,(R Z5746 u127 127),Z1835,Z1835⟩,⟨Z2623,(R Z6476 u104 104),Z2623,Z2623⟩,⟨Z3739,(R (R Z7413 u28 28) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4184 u84 84),(R (R Z7695 u28 28) u116 116),(R u65 Z66 65)⟩,⟨Z1114,Z5260,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6010 u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6724,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4472,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u29 Z1461 29),(R Z5472 u127 127),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2279,Z6188,Z2279,Z2279⟩,⟨Z3352,Z6830,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z596 76),Z4675,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1744,(R Z5662 u127 127),Z1744,Z1744⟩,⟨Z2455,Z6352,Z2455,Z2455⟩,⟨Z3569,(R Z7097 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z882 26),(R Z5136 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1885,Z5777,Z1885,Z1885⟩,⟨Z2665,(R Z6538 u28 28),Z2665,Z2665⟩,⟨Z3789,Z7500,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4247,(R (R Z7752 u28 28) u116 116),(R Z162 u12 12)⟩,⟨(R u7 Z1148 7),Z5287,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2160 u58 58),Z6046,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6762 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4510 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u29 Z1566 29),(R (R Z5505 u117 117) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2316 u61 61),(R Z6228 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,Z6852,Z3390,Z3390⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4716 u117 117),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1764,Z5693,Z1764,Z1764⟩,⟨(R Z2503 u80 80),Z6386,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3619,(R Z7251 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z938,(R (R Z5156 u84 84) u127 127),Z938,Z938⟩,⟨Z1927,(R Z5831 u127 127),Z1927,Z1927⟩,⟨Z2738,Z6586,Z2738,Z2738⟩,⟨Z3854,Z7561,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨Z989,(R (R Z5192 u84 84) u127 127),Z989,Z989⟩,⟨(R u7 Z1992 7),(R Z5868 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6646 u116 116),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z270,(R Z4355 u117 117),Z7814,Z270⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5433,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2228 107),Z6108,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3209 126),Z6795,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4568,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1643,Z5612,Z1643,Z1643⟩,⟨(R u62 Z2365 62),Z6280,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,(R Z6879 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),(R Z5089 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,(R Z5731 u127 127),Z1823,Z1823⟩,⟨(R Z2582 u58 58),Z6440,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3708,(R Z7358 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4160 u84 84),Z7637,(R u1 Z38 1)⟩,⟨Z1083,(R Z5243 u117 117),Z1083,Z1083⟩,⟨(R Z2054 u56 56),Z5982,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2954 121),Z6692,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4447,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1381,Z5457,Z1381,Z1381⟩,⟨(R (R Z2264 u12 12) u43 43),Z6160,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3319,Z6814,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z575 76),(R Z4646 u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1695 65),(R Z5639 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2425,(R Z6324 u80 80),Z2425,Z2425⟩,⟨Z3528,(R Z6995 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),(R Z5121 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,Z5761,Z1846,Z1846⟩,⟨Z2651,(R Z6486 u116 116),Z2651,Z2651⟩,⟨Z3754,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4204,(R Z7728 u116 116),(R u65 Z70 65)⟩,⟨(R Z1125 u118 118),(R Z5264 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2128 121),Z6018,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z6743 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4485,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5487 u127 127),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2285,Z6198,Z2285,Z2285⟩,⟨Z3359,(R Z6839 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u29 Z615 29),Z4688,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1751,Z5667,Z1751,Z1751⟩,⟨Z2461,(R Z6362 u28 28),Z2461,Z2461⟩,⟨Z3575,(R (R Z7165 u104 104) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5141 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1895,(R Z5784 u117 117),Z1895,Z1895⟩,⟨Z2674,(R Z6548 u28 28),Z2674,Z2674⟩,⟨Z3805,(R Z7512 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4318,(R (R Z7759 u28 28) u104 104),(R Z166 u12 12)⟩,⟨Z1187,Z5292,Z1187,Z1187⟩,⟨Z2173,(R Z6062 u28 28),Z2173,Z2173⟩,⟨(R Z3118 u116 116),(R Z6769 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4524,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1572,Z5591,Z1572,Z1572⟩,⟨(R Z2321 u61 61),Z6238,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,Z6856,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4720 u117 117) u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1788,Z5700,Z1788,Z1788⟩,⟨Z2507,(R Z6396 u116 116),Z2507,Z2507⟩,⟨Z3642,Z7262,Z3642,Z3642⟩⟩,⟨⟨Z943,(R Z5170 u84 84),Z943,Z943⟩,⟨Z1937,Z5838,Z1937,Z1937⟩,⟨(R Z2744 u61 61),(R Z6596 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3861,(R Z7568 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,Z7581,(R u1 Z6 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5176 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5846 u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u62 Z2789 62),(R Z6612 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,Z7772,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5299 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2186,Z6078,Z2186,Z2186⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6774 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4536,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5598,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2342,Z6248,Z2342,Z2342⟩,⟨Z3428,Z6863,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R Z5060 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1796 107),Z5709,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2541 121),(R Z6410 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7288 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3942,(R Z7607 u104 104),(R u65 Z26 65)⟩,⟨(R u29 Z1038 29),Z5215,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2016 71),Z5960,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6664,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u78 Z290 78),Z4421,(R (R Z7825 u104 104) u116 116),(R u78 Z290 78)⟩,⟨Z1360,(R Z5439 u117 117),Z1360,Z1360⟩,⟨(R u107 Z2236 107),Z6118,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6801 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4584,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1656 u80 80),Z5626,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 Z2386 126),(R Z6296 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R Z6915 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5095 u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1828,(R Z5737 u127 127),Z1828,Z1828⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6454 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3725,(R Z7393 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4171 u84 84),(R (R Z7650 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),Z5251,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2091 57),Z5994,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2959 121),(R Z6710 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4456 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,(R Z5463 u127 127),Z1392,Z1392⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6174 u80 80),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3327,Z6820,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z586 76),Z4655,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1723,(R Z5648 u117 117),Z1723,Z1723⟩,⟨Z2431,(R Z6336 u80 80),Z2431,Z2431⟩,⟨Z3546,(R Z7017 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z856 65),(R Z5127 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u104 104),Z5768,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2658,Z6508,Z2658,Z2658⟩,⟨Z3763,Z7490,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4226,(R Z7738 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5271,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z6028,Z2145,Z2145⟩,⟨(R u121 Z3046 121),Z6755,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4496,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R Z5493 u127 127),Z1553,Z1553⟩,⟨Z2297,Z6210,Z2297,Z2297⟩,⟨Z3378,(R Z6844 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z632 78),Z4702,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1757,Z5685,Z1757,Z1757⟩,⟨Z2472,Z6372,Z2472,Z2472⟩,⟨Z3594,Z7207,Z3594,Z3594⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5147 u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1919,Z5821,Z1919,Z1919⟩,⟨Z2682,(R Z6560 u28 28),Z2682,Z2682⟩,⟨Z3825,(R (R Z7529 u28 28) u116 116),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R Z7589 u28 28),(R u1 Z14 1)⟩,⟨Z974,(R Z5181 u84 84),Z974,Z974⟩,⟨(R (R Z1976 u104 104) u118 118),Z5855,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2836,(R Z6622 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4344,(R Z7798 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1224 120),Z5305,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2220 107),Z6086,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3198 126),(R Z6780 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4548,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1614,Z5603,Z1614,Z1614⟩,⟨Z2347,Z6258,Z2347,Z2347⟩,⟨Z3445,(R Z6867 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R Z5065 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1808 107),(R Z5713 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2556 u117 117),Z6420,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,Z7323,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4132 u84 84),(R Z7616 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5235,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z5968,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z6674 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4430,(R (R Z7835 u104 104) u116 116),(R u7 Z305 7)⟩,⟨Z1369,Z5447,Z1369,Z1369⟩,⟨(R u107 Z2240 107),(R Z6130 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3302 126),Z6806,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4624,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1663 1),(R Z5631 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6304 u80 80),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3512,Z6952,Z3512,Z3512⟩⟩,⟨⟨Z811,(R Z5100 u84 84),Z811,Z811⟩,⟨Z1832,(R Z5742 u127 127),Z1832,Z1832⟩,⟨Z2616,Z6464,Z2616,Z2616⟩,⟨Z3733,(R (R Z7406 u80 80) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4176 u84 84) u117 117),(R Z7676 u116 116),(R u65 Z63 65)⟩,⟨Z1105,Z5256,Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6002,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z6719,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4466 u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u76 Z1430 76),Z5468,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2276 107),Z6182,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3339,(R Z6824 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4668,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1730,Z5658,Z1730,Z1730⟩,⟨(R u107 Z2440 107),(R (R Z6344 u80 80) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3564,(R Z7051 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u26 Z875 26),(R Z5132 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5773 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2662 u116 116),(R Z6528 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3782,(R Z7496 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4232,(R (R Z7746 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5276 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2154,Z6040,Z2154,Z2154⟩,⟨(R u121 Z3059 121),(R Z6759 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨Z1558,Z5501,Z1558,Z1558⟩,⟨Z2306,Z6222,Z2306,Z2306⟩,⟨Z3385,Z6849,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z686 78),(R Z4707 u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1761,(R Z5689 u117 117),Z1761,Z1761⟩,⟨Z2486,Z6380,Z2486,Z2486⟩,⟨Z3614,(R Z7246 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z926,(R Z5152 u84 84),Z926,Z926⟩,⟨(R Z1923 u117 117),(R Z5827 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2726,Z6576,Z2726,Z2726⟩,⟨Z3837,(R Z7550 u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R Z7593 u28 28),(R u1 Z18 1)⟩,⟨Z982,(R (R Z5186 u84 84) u127 127),Z982,Z982⟩,⟨(R u7 Z1986 7),(R Z5862 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2848 u56 56),(R Z6636 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z247,Z4352,Z7804,Z247⟩,⟨(R u121 Z1277 121),(R Z5312 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2224 107),Z6098,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3203 126),(R (R Z6791 u80 80) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z4562,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5609,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2356 62),Z6272,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3469,(R Z6875 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5069 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,Z5726,Z1820,Z1820⟩,⟨Z2573,(R Z6432 u104 104),Z2573,Z2573⟩,⟨Z3696,Z7334,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4148 u84 84),(R Z7628 u116 116),(R u65 Z34 65)⟩,⟨Z1079,Z5240,Z1079,Z1079⟩,⟨Z2048,Z5976,Z2048,Z2048⟩,⟨(R u121 Z2951 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4442,(R (R Z7846 u104 104) u116 116),(R u7 Z315 7)⟩,⟨Z1376,(R Z5453 u127 127),Z1376,Z1376⟩,⟨Z2254,Z6148,Z2254,Z2254⟩,⟨(R u126 Z3306 126),Z6811,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4641,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1689 65),Z5636,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2409,(R Z6314 u80 80),Z2409,Z2409⟩,⟨Z3522,(R Z6966 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),(R Z5117 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R Z5748 u117 117),Z1836,Z1836⟩,⟨Z2632,Z6478,Z2632,Z2632⟩,⟨Z3741,(R (R Z7418 u80 80) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4187 u84 84) u127 127),(R Z7713 u104 104),(R u65 Z67 65)⟩,⟨Z1116,Z5261,Z1116,Z1116⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6012 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6726 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4474,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5482,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2280,Z6192,Z2280,Z2280⟩,⟨Z3353,Z6832,Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4680 u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1746,Z5664,Z1746,Z1746⟩,⟨Z2456,Z6354,Z2456,Z2456⟩,⟨Z3570,(R Z7153 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z887,(R (R Z5137 u84 84) u127 127),Z887,Z887⟩,⟨Z1888,(R Z5778 u127 127),Z1888,Z1888⟩,⟨Z2668,(R Z6542 u28 28),Z2668,Z2668⟩,⟨Z3792,Z7501,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4248,(R Z7753 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1149 7),(R Z5288 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u58 58),Z6048,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6765,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4511 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u29 Z1568 29),(R Z5508 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2318 u61 61),Z6232,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3412,Z6853,Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z4717 u117 117) u127 127),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1765,(R Z5694 u117 117),Z1765,Z1765⟩,⟨(R (R Z2504 u80 80) u104 104),Z6390,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3620,(R (R Z7255 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z940,(R Z5165 u84 84),Z940,Z940⟩,⟨Z1928,(R Z5833 u117 117),Z1928,Z1928⟩,⟨(R Z2740 u61 61),Z6588,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3858,Z7563,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,Z7598,(R u65 Z22 65)⟩,⟨(R Z991 u28 28),Z5209,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1993 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2913 120),(R Z6648 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4356 u117 117),(R Z7821 u116 116),(R Z271 u14 14)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5435,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u107 Z2230 107),(R Z6110 u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6796 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z493,Z4571,Z493,Z493⟩,⟨Z1650,(R Z5613 u117 117),Z1650,Z1650⟩,⟨(R u126 Z2377 126),Z6284,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3475,Z6880,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z749 71),(R Z5090 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,Z5732,Z1824,Z1824⟩,⟨(R Z2585 u58 58),(R Z6442 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3710,Z7364,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4162 u84 84),(R Z7643 u28 28),(R u1 Z39 1)⟩,⟨Z1086,Z5245,Z1086,Z1086⟩,⟨(R Z2055 u56 56),Z5984,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),(R Z6694 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4448,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1384,Z5458,Z1384,Z1384⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6162 u116 116),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3321,Z6815,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z576 76),(R Z4648 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1698 65),Z5641,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2426 u43 43),(R Z6328 u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3530,(R Z6997 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z849 65),(R Z5122 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,Z5762,Z1848,Z1848⟩,⟨Z2652,(R Z6488 u116 116),Z2652,Z2652⟩,⟨Z3756,(R (R Z7469 u80 80) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4206,(R Z7734 u28 28),(R u65 Z71 65)⟩,⟨(R Z1126 u118 118),Z5266,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R Z6746 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4486,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u29 (R Z1473 u25 25) 29) u61 61),Z5488,(R (R u29 (R Z1473 u25 25) 29) u61 61),(R (R u29 (R Z1473 u25 25) 29) u61 61)⟩,⟨(R u76 Z2286 76),Z6200,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3372,(R Z6840 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u29 Z618 29),(R Z4691 u127 127),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1752,Z5670,Z1752,Z1752⟩,⟨Z2463,(R Z6364 u28 28),Z2463,Z2463⟩,⟨Z3579,(R Z7168 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5142 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5785 u117 117) u127 127),Z1897,Z1897⟩,⟨Z2675,(R (R Z6550 u28 28) u104 104),Z2675,Z2675⟩,⟨Z3806,Z7514,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4319,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u76 Z182 76)⟩,⟨Z1193,Z5293,Z1193,Z1193⟩,⟨Z2177,(R Z6064 u28 28),Z2177,Z2177⟩,⟨(R Z3119 u116 116),Z6770,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4526,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1578,Z5592,Z1578,Z1578⟩,⟨Z2323,Z6240,Z2323,Z2323⟩,⟨Z3422,Z6857,Z3422,Z3422⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4730 u127 127),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1789 u43 43),(R Z5701 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2509 57),Z6398,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R Z7273 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z958,(R (R Z5171 u84 84) u127 127),Z958,Z958⟩,⟨Z1945,(R Z5839 u117 117),Z1945,Z1945⟩,⟨(R Z2745 u61 61),Z6600,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3862,Z7569,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,Z7585,(R u1 Z7 1)⟩,⟨(R Z969 u87 87),(R (R Z5177 u84 84) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5848 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u62 Z2790 62),Z6614,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4332,(R Z7777 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u56 56),Z5301,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2187,Z6080,Z2187,Z2187⟩,⟨(R u62 Z3191 62),Z6776,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,(R Z4540 u117 117),Z436,Z436⟩,⟨(R (R Z1604 u87 87) u127 127),Z5600,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2344,Z6252,Z2344,Z2344⟩,⟨Z3430,(R Z6864 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R Z5061 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,Z5710,Z1797,Z1797⟩,⟨(R u121 Z2542 121),(R Z6412 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z7308,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3947,Z7612,(R u65 Z27 65)⟩,⟨Z1046,Z5216,Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z5962,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6666 u116 116),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z291 78),Z4422,Z7827,(R u78 Z291 78)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5441,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u107 Z2237 107),Z6120,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6803,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4586 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1657 u80 80),Z5627,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 Z2388 126),(R Z6298 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,Z6919,Z3503,Z3503⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5096 u84 84),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1829,Z5738,Z1829,Z1829⟩,⟨(R Z2611 u118 118),(R Z6456 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3727,(R Z7398 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4172 u84 84),Z7654,(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),Z5252,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2093 57),Z5996,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2960 121),(R Z6712 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4462,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,Z5465,Z1393,Z1393⟩,⟨(R u107 Z2273 107),(R Z6176 u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,Z6821,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z587 76),(R Z4658 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1724,(R (R Z5649 u117 117) u127 127),Z1724,Z1724⟩,⟨(R u107 Z2432 107),(R Z6338 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3547,(R Z7020 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z864,(R Z5128 u84 84),Z864,Z864⟩,⟨(R (R Z1867 u104 104) u116 116),Z5769,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2659,Z6512,Z2659,Z2659⟩,⟨Z3776,(R Z7491 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4228,(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z5272,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2147,Z6030,Z2147,Z2147⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6756,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4498 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u29 Z1554 29),(R Z5495 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2299,Z6212,Z2299,Z2299⟩,⟨Z3380,(R Z6845 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z651 u93 93),Z4703,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1758,(R Z5686 u127 127),Z1758,Z1758⟩,⟨(R Z2475 u64 64),Z6374,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3596,(R Z7217 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z917,(R Z5149 u84 84),Z917,Z917⟩,⟨(R Z1920 u117 117),(R Z5822 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2686,(R (R Z6562 u28 28) u116 116),Z2686,Z2686⟩,⟨Z3830,Z7532,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R Z7590 u28 28),(R u1 Z15 1)⟩,⟨Z976,(R (R Z5182 u84 84) u127 127),Z976,Z976⟩,⟨Z1977,(R Z5856 u127 127),Z1977,Z1977⟩,⟨Z2837,Z6626,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4346,Z7799,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5306 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2221 107),Z6090,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3199 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4551 u127 127),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5604 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2348,Z6260,Z2348,Z2348⟩,⟨Z3446,(R Z6869 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z5066 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z5715,Z1814,Z1814⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3690,Z7325,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4140 u84 84),(R Z7621 u116 116),(R u65 Z31 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5236,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R Z5970 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6678 u104 104),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4431,(R Z7838 u116 116),(R u7 Z306 7)⟩,⟨Z1372,Z5448,Z1372,Z1372⟩,⟨(R u107 Z2241 107),Z6134,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3303 126),Z6807,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4628,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u1 Z1666 1),Z5632,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6308 u80 80),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3517,(R Z6954 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5101 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,(R Z5743 u117 117),Z1833,Z1833⟩,⟨Z2619,Z6468,Z2619,Z2619⟩,⟨Z3735,(R Z7408 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4182 u84 84),(R Z7688 u28 28),(R u65 Z64 65)⟩,⟨Z1108,(R Z5257 u127 127),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6004,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2964 121),(R Z6721 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z334,(R Z4467 u127 127),Z334,Z334⟩,⟨(R u76 Z1439 76),(R Z5469 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6184,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3341,Z6826,Z3341,Z3341⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4670 u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1734,(R Z5659 u117 117),Z1734,Z1734⟩,⟨(R Z2451 u127 127),(R Z6348 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3566,(R Z7066 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z877,(R Z5133 u84 84),Z877,Z877⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨(R Z2663 u116 116),(R Z6534 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3783,Z7498,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4236,(R (R Z7749 u28 28) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),Z5285,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u58 58),(R Z6042 u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6760,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4507,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1560,(R Z5502 u127 127),Z1560,Z1560⟩,⟨Z2310,Z6224,Z2310,Z2310⟩,⟨Z3386,Z6850,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z695 78),(R Z4708 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1762,Z5691,Z1762,Z1762⟩,⟨(R Z2501 u104 104),(R Z6382 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3615,(R Z7248 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z930,(R (R Z5153 u84 84) u117 117),Z930,Z930⟩,⟨Z1924,(R Z5828 u117 117),Z1924,Z1924⟩,⟨Z2729,Z6580,Z2729,Z2729⟩,⟨Z3840,(R Z7558 u104 104),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R Z7594 u28 28),(R u65 Z19 65)⟩,⟨Z983,(R (R Z5188 u84 84) u117 117),Z983,Z983⟩,⟨(R u7 Z1987 7),(R Z5864 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u56 56),Z6640,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4353 u117 117),(R Z7808 u104 104),(R Z268 u14 14)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5431,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2225 107),Z6102,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3205 126),Z6793,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z4564,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1634,Z5610,Z1634,Z1634⟩,⟨(R u62 Z2360 62),(R Z6276 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3470,(R (R Z6876 u104 104) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),(R Z5071 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,(R Z5728 u117 117),Z1821,Z1821⟩,⟨Z2576,Z6434,Z2576,Z2576⟩,⟨Z3703,(R Z7353 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4150 u84 84),(R Z7630 u116 116),(R u1 Z36 1)⟩,⟨Z1080,Z5241,Z1080,Z1080⟩,⟨Z2052,Z5978,Z2052,Z2052⟩,⟨(R u121 Z2952 121),(R Z6688 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4443,(R Z7849 u116 116),(R u7 Z316 7)⟩,⟨Z1378,Z5454,Z1378,Z1378⟩,⟨Z2256,(R Z6150 u104 104),Z2256,Z2256⟩,⟨Z3317,Z6812,Z3317,Z3317⟩⟩,⟨⟨(R u107 Z538 107),Z4643,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1692 65),(R Z5637 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2415,(R Z6316 u80 80),Z2415,Z2415⟩,⟨Z3525,Z6985,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z843 65),(R Z5119 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,(R (R Z5749 u117 117) u127 127),Z1837,Z1837⟩,⟨Z2635,Z6480,Z2635,Z2635⟩,⟨Z3750,(R (R Z7421 u80 80) u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4188 u84 84) u127 127),(R Z7716 u116 116),(R u65 Z68 65)⟩,⟨Z1119,Z5262,Z1119,Z1119⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6014,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3018,(R Z6729 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),Z4482,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5484 u117 117),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u76 Z2281 76),(R Z6194 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3355,Z6836,Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4686,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1749,Z5665,Z1749,Z1749⟩,⟨Z2458,Z6356,Z2458,Z2458⟩,⟨Z3572,(R Z7156 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z897,(R Z5138 u84 84),Z897,Z897⟩,⟨Z1893,Z5781,Z1893,Z1893⟩,⟨Z2669,(R Z6544 u28 28),Z2669,Z2669⟩,⟨Z3801,(R Z7502 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z164,(R Z4251 u127 127),(R Z7755 u28 28),Z164⟩,⟨Z1182,Z5290,Z1182,Z1182⟩,⟨(R Z2162 u58 58),Z6050,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6766,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4514,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1569 29),Z5588,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2319 u61 61),(R Z6234 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3413,(R Z6854 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z4718 u117 117) u127 127),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1768,Z5696,Z1768,Z1768⟩,⟨(R (R Z2505 u80 80) u104 104),Z6392,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3635,Z7259,Z3635,Z3635⟩⟩,⟨⟨Z941,(R Z5166 u84 84),Z941,Z941⟩,⟨Z1930,(R (R Z5834 u117 117) u127 127),Z1930,Z1930⟩,⟨(R Z2741 u61 61),Z6592,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3859,(R Z7564 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,Z7599,(R u65 Z23 65)⟩,⟨(R Z992 u28 28),Z5210,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1995 7),Z5954,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6652,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z287 78),Z4362,Z7822,(R u78 Z287 78)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5436,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),(R Z6112 u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3230,Z6797,Z3230,Z3230⟩⟩,⟨⟨(R Z514 u12 12),(R Z4576 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1653 u80 80),Z5615,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 Z2380 126),(R Z6288 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,(R Z6881 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z751 71),(R Z5091 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,Z5733,Z1825,Z1825⟩,⟨(R Z2586 u58 58),(R Z6444 u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3712,Z7367,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4166 u84 84),(R Z7645 u28 28),(R u1 Z40 1)⟩,⟨Z1088,(R Z5246 u127 127),Z1088,Z1088⟩,⟨(R Z2056 u56 56),Z5988,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2956 121),(R Z6702 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4452,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1388,Z5459,Z1388,Z1388⟩,⟨(R u107 Z2269 107),(R Z6164 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,(R Z6816 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z580 76),Z4650,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1703 65),(R Z5642 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2427 u43 43),(R (R Z6330 u80 80) u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3531,(R (R Z6999 u28 28) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5123 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,(R Z5764 u117 117),Z1853,Z1853⟩,⟨Z2655,Z6492,Z2655,Z2655⟩,⟨Z3759,(R (R Z7472 u80 80) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,Z4208,(R Z7735 u28 28),Z88⟩,⟨(R Z1127 u118 118),(R Z5267 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2140,(R Z6022 u116 116),Z2140,Z2140⟩,⟨(R u57 Z3029 57),Z6748,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4490,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1541 126),Z5489,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u76 Z2287 76),Z6202,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3373,(R Z6841 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z621 u14 14),(R Z4692 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1754,(R Z5671 u127 127),Z1754,Z1754⟩,⟨Z2465,Z6366,Z2465,Z2465⟩,⟨Z3589,Z7179,Z3589,Z3589⟩⟩,⟨⟨(R Z913 u84 84),(R Z5143 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1898,(R Z5788 u127 127),Z1898,Z1898⟩,⟨Z2676,(R (R Z6552 u28 28) u104 104),Z2676,Z2676⟩,⟨Z3809,Z7515,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4322,(R (R Z7764 u28 28) u116 116),(R u76 Z185 76)⟩,⟨Z1199,(R Z5294 u117 117),Z1199,Z1199⟩,⟨Z2180,Z6068,Z2180,Z2180⟩,⟨Z3120,Z6771,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z424 65),Z4528,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1585,(R Z5594 u117 117),Z1585,Z1585⟩,⟨Z2332,Z6242,Z2332,Z2332⟩,⟨Z3424,(R Z6858 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z705,(R Z4731 u127 127),Z705,Z705⟩,⟨(R Z1790 u43 43),(R Z5703 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2512 57),Z6400,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7276 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5172 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1950,Z5841,Z1950,Z1950⟩,⟨(R u62 Z2777 62),Z6602,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,Z7572,Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38338 ok38338)
