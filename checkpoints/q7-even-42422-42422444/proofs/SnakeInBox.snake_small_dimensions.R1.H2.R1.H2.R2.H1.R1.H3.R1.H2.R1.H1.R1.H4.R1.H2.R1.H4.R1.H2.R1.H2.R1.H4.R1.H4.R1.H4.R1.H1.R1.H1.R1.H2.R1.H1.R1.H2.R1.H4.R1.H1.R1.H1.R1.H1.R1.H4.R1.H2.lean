import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s32744 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885426183) (lf 90117) (lf 90117)) (node (lf 58827831877675) (lf 7896125283639350624284) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513262256455483408) (lf 1035944469373599828) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 958547) (lf 909804095509413900) (lf 958547) (lf 958547))) (node (node (lf 106507) (lf 1053947873035026443) (lf 106507) (lf 106507)) (node (lf 1499315) (lf 7896071249239915102252) (lf 1499315) (lf 1499315)) (node (lf 53332287332425) (lf 137998105100300) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105593) (lf 999890383049900064) (lf 2105593) (lf 2105593))) (node (node (lf 3422773267) (lf 12214288438) (lf 3422773267) (lf 3422773267)) (node (lf 1597507) (lf 8486457137089800208438) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 1130534361507938372) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309867)) (node (node (lf 120956816359564) (lf 125359358771296) (lf 120956816359564) (lf 120956816359564)) (node (lf 58829040083011) (lf 8265060184905422045248) (lf 58829040083011) (lf 58829040083011)) (node (lf 1892553) (lf 882806691161735176) (lf 1892553) (lf 1892553)) (lf 3514795))) (node (node (node (lf 1597573) (lf 15033524320) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 1026906483659063324) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632900) (lf 8486511197877514797142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1126035161941164210) (lf 909808493555613716) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112710479093893) (lf 1053959967663112203) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 918828888023990316) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905638600) (lf 1130494776001740822) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913))) (node (node (lf 14295408787) (lf 15033172026) (lf 14295408787) (lf 14295408787)) (node (lf 55531042054213) (lf 1026926274868150330) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942040) (lf 5534689829625983565832) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3277119)) (node (node (lf 53328528793629) (lf 1116978477548240924) (lf 53328528793629) (lf 53328528793629)) (node (lf 1679437) (lf 1053947873035239488) (lf 1679437) (lf 1679437)) (node (lf 13355929156955920744490) (lf 8781650052977196253192) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3211631))) (node (node (node (lf 1409392645) (lf 864776899690758172) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 6040272936) (lf 3288719399) (lf 3288719399)) (node (lf 990909030104334484) (lf 137999850315814) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 828753600967917590) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695889) (lf 117658213859356) (lf 1695889) (lf 1695889)) (node (lf 3959840811) (lf 8634103141776224976940) (lf 3959840811) (lf 3959840811)) (node (lf 12765570287405265141786) (lf 1130525562596212762) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178773) (lf 999900283755282474) (lf 3178773) (lf 3178773))) (node (node (lf 963857191810515078) (lf 116561655005256) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117111747289221) (lf 1035940071326974010) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 7231799291609604079624) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 11476983971) (lf 7527091322972686172188) (lf 11476983971) (lf 11476983971)) (node (lf 130305886822541) (lf 8486457146985404858440) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 7453160222693544607756) (lf 7315693613) (lf 7315693613)) (lf 3506553))) (node (node (node (lf 319495) (lf 6040272907) (lf 319495) (lf 319495)) (node (lf 35737416622121) (lf 819749696221659180) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415255) (lf 1130511267736879112) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056427) (lf 747682205236772890) (lf 2056427) (lf 2056427))) (node (node (lf 2214731785) (lf 15301640232) (lf 2214731785) (lf 2214731785)) (node (lf 532511) (lf 8265006136212335362102) (lf 532511) (lf 532511)) (node (lf 14832803997) (lf 1130525563401519142) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 999910180299456586) (lf 3211553) (lf 3211553))) (node (node (lf 86871821664394) (lf 14227816532) (lf 86871821664394) (lf 86871821664394)) (node (lf 4899528773) (lf 1026943867054456890) (lf 4899528773) (lf 4899528773)) (node (lf 56631493189671) (lf 972852292208558088) (lf 56631493189671) (lf 56631493189671)) (lf 3359063)) (node (node (lf 88859811120682653817520134) (lf 1116978477548388380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731143) (lf 1008918473160212556) (lf 7449731143) (lf 7449731143)) (node (lf 7449960495) (lf 828753600296828940) (lf 7449960495) (lf 7449960495)) (lf 100064618266635)))) (node (node (node (node (lf 548871) (lf 13691314252) (lf 548871) (lf 548871)) (node (lf 90068884532267569981440010) (lf 8633995046589074866204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933395) (lf 8486511196778003169364) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 8781559983183671934988) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 109957203165195) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 8486367059599694495788) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438565960) (lf 1130485979774369812) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105537) (lf 909823886718533664) (lf 2105537) (lf 2105537))) (node (node (lf 14161191059) (lf 116560447045686) (lf 14161191059) (lf 14161191059)) (node (lf 5570617411) (lf 1026920777310224438) (lf 5570617411) (lf 5570617411)) (node (lf 122609909481630) (lf 138004682096710) (lf 122609909481630) (lf 122609909481630)) (lf 3457325)) (node (node (lf 270367) (lf 126459138850916) (lf 270367) (lf 270367)) (node (lf 99739700883462732043010058) (lf 9150503900445091135552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040009) (lf 882780298453483528) (lf 2040009) (lf 2040009)) (lf 3457381))) (node (node (node (lf 1597575) (lf 15436144742) (lf 1597575) (lf 1597575)) (node (lf 11068532865973856059404) (lf 8412724189696705167388) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102762974726248130400518164) (lf 1053965465221333082) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 7453250299084138692628) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 1035951068658057312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107986675685277862) (lf 8633995055385167888428) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1117015867454554312) (lf 1130514567211335702) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765))) (node (node (lf 14295408773) (lf 16643981370) (lf 14295408773) (lf 14295408773)) (node (lf 97926681079912863791333380) (lf 954873077803057210) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 6493920521460625080328) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 87046201075363972919820304) (lf 7379472334386467536924) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336231399437) (lf 8634085138372831739968) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 6124985642184786214924) (lf 131407411765419) (lf 131407411765419)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 94561892663303) (lf 10000343173) (lf 10000343173)) (node (lf 385067) (lf 918844280247222312) (lf 385067) (lf 385067)) (node (lf 52232775720983) (lf 138002266234954) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 792716002487304214) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (node (lf 4362575931) (lf 900819985864540214) (lf 4362575931) (lf 4362575931)) (node (lf 6241869901) (lf 138000520839200) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 8191327239711350259754) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 125357748158536) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 116554273030202) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162520133) (lf 8191029983444245594120) (lf 59930162520133) (lf 59930162520133)) (lf 3457357)) (node (node (lf 15235113123) (lf 8486322014807327686684) (lf 15235113123) (lf 15235113123)) (node (lf 1062970472097464460) (lf 9150548940839411433544) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726093) (lf 6272586616372495335436) (lf 15906726093) (lf 15906726093)) (lf 3375485))) (node (node (node (lf 1368199) (lf 126453166161978) (lf 1368199) (lf 1368199)) (node (lf 91880723694654925561987088) (lf 864785690750566444) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999917878962176150) (lf 1130522262853320712) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1711431637323710524) (lf 8191120065332397817882) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 270353) (lf 100067101294636) (lf 270353) (lf 270353)) (node (lf 483359) (lf 9150449851752004452406) (lf 483359) (lf 483359)) (node (lf 53332690034775) (lf 138000118366250) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 972885277557702724) (lf 3162407) (lf 3162407))) (node (node (lf 33537319477275) (lf 136353669906516) (lf 33537319477275) (lf 33537319477275)) (node (lf 4899528713) (lf 1035953265466703930) (lf 4899528713) (lf 4899528713)) (node (lf 13208400242012121219142) (lf 7231871349203642138632) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227993)) (node (node (lf 819750800901554310) (lf 864776896402423836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040845519) (lf 8412724216084984234060) (lf 16040845519) (lf 16040845519)) (node (lf 16040943847) (lf 765688907164893196) (lf 16040943847) (lf 16040943847)) (lf 10469212171)))) (node (node (node (node (lf 286739) (lf 14228185172) (lf 286739) (lf 286739)) (node (lf 1053937981860438154) (lf 8486457122796149047324) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 6272586620770541846548) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 1026932874555457612) (lf 1155085) (lf 1155085)) (node (lf 12349489300) (lf 900814489514475564) (lf 12349489300) (lf 12349489300)) (node (lf 123709622509769) (lf 1130496974890811412) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 122058139484192) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 128655075131446) (lf 12013756563) (lf 12013756563)) (node (lf 15235326147) (lf 9150593966940080570422) (lf 15235326147) (lf 15235326147)) (node (lf 6510338081) (lf 5460866824533992112136) (lf 6510338081) (lf 6510338081)) (lf 3244337)) (node (node (lf 6375596059) (lf 136354877866086) (lf 6375596059) (lf 6375596059)) (node (lf 113813212455107) (lf 8634031095177303195712) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030211084331) (lf 8781532959386884407304) (lf 61030211084331) (lf 61030211084331)) (lf 3408231))) (node (node (node (lf 1335443) (lf 15704612970) (lf 1335443) (lf 1335443)) (node (lf 11611234445) (lf 8634103132980131954716) (lf 11611234445) (lf 11611234445)) (node (lf 121510330785989) (lf 1117019159478976602) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 882786895523250196) (lf 8121147447) (lf 8121147447))) (node (node (lf 253969) (lf 10469310492) (lf 253969) (lf 253969)) (node (lf 1107986125593821334) (lf 8634031084182186917932) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909905995) (lf 1130494776270176282) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293453) (lf 882796791127900198) (lf 3293453) (lf 3293453))) (node (node (lf 10256777031044682629126) (lf 117660629778496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907840311491) (lf 1035937872303685690) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806307) (lf 7453151213295266594824) (lf 6778806307) (lf 6778806307)) (lf 3342661)) (node (node (lf 3422871587) (lf 774704903854850076) (lf 3422871587) (lf 3422871587)) (node (lf 51132458639373) (lf 9150620994035402981440) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 7231790286609372577804) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424627))) (node (node (node (lf 1155205) (lf 1053936880133685292) (lf 1155205) (lf 1155205)) (node (lf 909359) (lf 1117010363385823272) (lf 909359) (lf 909359)) (node (lf 65426780905495) (lf 1130484879457419272) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161204) (lf 882787995034877974) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695903) (lf 475176) (lf 1695903) (lf 1695903)) (node (lf 4362575901) (lf 1008906378532044854) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 138004682096672) (lf 6510321693) (lf 6510321693)) (node (lf 3326231) (lf 8191327243009885143088) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 117661435084876) (lf 50031738740763) (lf 50031738740763)) (node (lf 47833655337027) (lf 1053958868151468090) (lf 47833655337027) (lf 47833655337027)) (node (lf 1603345245797105732) (lf 8191047997842755108872) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3260753)) (node (node (lf 1876141) (lf 900805692213379100) (lf 1876141) (lf 1876141)) (node (lf 647243) (lf 8634103157169387765832) (lf 647243) (lf 647243)) (node (lf 1941677) (lf 7453178237092054122508) (lf 1941677) (lf 1941677)) (lf 3473789))) (node (node (node (lf 9740205152083120300038) (lf 900825483422728203) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879702701) (lf 1008900880973905964) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553951382) (lf 1130484879725854732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105581) (lf 909828290133966874) (lf 2105581) (lf 2105581))) (node (node (lf 11879456905) (lf 112161729380396) (lf 11879456905) (lf 11879456905)) (node (lf 4362477601) (lf 8265060179407863906358) (lf 4362477601) (lf 4362477601)) (node (lf 53332690001951) (lf 138000521019440) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 999910174259494982) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280076) (lf 126458199326806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5973286921) (lf 7527172407557188288576) (lf 5973286921) (lf 5973286921)) (node (lf 16577847527) (lf 8191102041038283653128) (lf 16577847527) (lf 16577847527)) (lf 3440987)) (node (node (lf 8486322024707295297670) (lf 8633941003393546321948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510190665) (lf 9150611993433217990732) (lf 6510190665) (lf 6510190665)) (node (lf 1076488969238724782) (lf 7231916387398939181068) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 11543085063)))) (node (node (node (node (lf 1106053) (lf 14362402902) (lf 1106053) (lf 1106053)) (node (lf 33538393350187) (lf 8265105201110486532124) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134419) (lf 1026938369496268886) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 747678904554356756) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 1008922874092453972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691307031) (lf 8633977040986658373676) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930389) (lf 1130525562193559572) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 999917870841004064) (lf 3350935) (lf 3350935))) (node (node (lf 1243008891726479364) (lf 13690830906) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1613893) (lf 954868679756480570) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 6493884492663606050824) (lf 123710025212121) (lf 123710025212121)) (lf 3391803)) (node (node (lf 10671579287) (lf 900805692213231644) (lf 10671579287) (lf 10671579287)) (node (lf 8634004080183119200394) (lf 9150548936441364922432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 58830516477995) (lf 8191264170624869285896) (lf 58830516477995) (lf 58830516477995)) (lf 3441003))) (node (node (node (lf 1089541) (lf 16644137080) (lf 1089541) (lf 1089541)) (node (lf 15906218125) (lf 900814488306286632) (lf 15906218125) (lf 15906218125)) (node (lf 121510330671253) (lf 9150621013826612281444) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 693636810684973078) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 105563585773596) (lf 1187979) (lf 1187979)) (node (lf 136352328261814) (lf 1026915279752085548) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287955625001034) (lf 1130511268944838682) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244303) (lf 8191327237512327004198) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532435) (lf 126456722931776) (lf 118208171532435) (lf 118208171532435)) (node (lf 112713432342661) (lf 963882476215304250) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 675614713043927048) (lf 15369789635) (lf 15369789635)) (lf 3260743)) (node (node (lf 1368227) (lf 8633850931400998748188) (lf 1368227) (lf 1368227)) (node (lf 112713566560397) (lf 8633995070778330677320) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742821) (lf 8191020978444014092300) (lf 7315742821) (lf 7315742821)) (lf 3408249))) (node (node (node (lf 1613957) (lf 1035927978913873974) (lf 1613957) (lf 1613957)) (node (lf 11745452199) (lf 819749694074175532) (lf 11745452199) (lf 11745452199)) (node (lf 122610110882003) (lf 1130494775062216712) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249018073) (lf 882790193923620890) (lf 17249018073) (lf 17249018073))) (node (node (lf 1140957193) (lf 14227767336) (lf 1140957193) (lf 1140957193)) (node (lf 532539) (lf 1116992771199549494) (lf 532539) (lf 532539)) (node (lf 15101305045) (lf 138001058676774) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 999906881764573252) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 126457528238156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217785703672605851654) (lf 125351037190202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 101164196823048) (lf 15906676933) (lf 15906676933)) (lf 3391829)) (node (node (lf 30239321546787) (lf 1008892084880883740) (lf 30239321546787) (lf 30239321546787)) (node (lf 5302214727) (lf 8486457149184428113996) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 765688905285763084) (lf 1957999) (lf 1957999)) (lf 3408255))) (node (node (node (lf 109960357789828) (lf 963875879145439243) (lf 109960357789828) (lf 109960357789828)) (node (lf 864788446912544912) (lf 1116987273641410604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 1130494775330652172) (lf 66526426882133) (lf 66526426882133)) (node (lf 974959) (lf 909811792090808346) (lf 974959) (lf 974959))) (node (node (lf 1812111379) (lf 123156845821996) (lf 1812111379) (lf 1812111379)) (node (lf 140750441873584) (lf 9150503894947532996662) (lf 140750441873584) (lf 140750441873584)) (node (lf 105784551419033653416149022) (lf 1130534360165761072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162411)) (node (node (lf 86321998758028) (lf 15301640282) (lf 86321998758028) (lf 86321998758028)) (node (lf 14564270217) (lf 9150485886046581620800) (lf 14564270217) (lf 14564270217)) (node (lf 135805726941351) (lf 8781415865796572561416) (lf 135805726941351) (lf 135805726941351)) (lf 3342687)) (node (node (lf 162730942472200) (lf 8265042150715703230492) (lf 162730942472200) (lf 162730942472200)) (node (lf 12396644405983100600336) (lf 8265105231896812109908) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1941681) (lf 972878683977744396) (lf 1941681) (lf 1941681)) (lf 12214255627))))) (node (node (node (node (node (lf 155653) (lf 12886007872) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 918820091930968092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 1053958868151517268) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 999876089399001100) (lf 974947) (lf 974947))) (node (node (lf 221195) (lf 918844280247222279) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 864785692495446060) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 1130514566540247052) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 93463186325536) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570256915) (lf 105565330604086) (lf 5570256915) (lf 5570256915)) (node (lf 4765294659) (lf 8412679167994082541622) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340830) (lf 138002265882694) (lf 123160269340830) (lf 123160269340830)) (lf 3326251)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (node (lf 58829979623499) (lf 8412634137495366893632) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711999689) (lf 101164197134344) (lf 16711999689) (lf 16711999689)) (lf 3375461))) (node (node (node (lf 1138823) (lf 15301927012) (lf 1138823) (lf 1138823)) (node (lf 11068316686594672508940) (lf 1035913683048022044) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 102762974726248130400632852) (lf 9150593984532266614870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991349) (lf 828753600833699860) (lf 991349) (lf 991349))) (node (node (lf 112711552835717) (lf 1117010364392734806) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669479) (lf 8265060173910305767468) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454570708) (lf 1130496975025029142) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260681) (lf 7453277330577507614758) (lf 3260681) (lf 3260681))) (node (node (lf 10537312389) (lf 15301640250) (lf 10537312389) (lf 10537312389)) (node (lf 55531042086981) (lf 1035933474257109050) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589668572) (lf 5682263782215928414216) (lf 140752589668572) (lf 140752589668572)) (lf 3309887)) (node (node (lf 53330676293661) (lf 6715389547731715719196) (lf 53330676293661) (lf 53330676293661)) (node (lf 5167996997) (lf 1116998268757950528) (lf 5167996997) (lf 5167996997)) (node (lf 13355938164155175485482) (lf 5534689831825006821388) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3244399))) (node (node (node (lf 4630618117) (lf 85771235835932) (lf 4630618117) (lf 4630618117)) (node (lf 401455) (lf 123151745237032) (lf 401455) (lf 401455)) (node (lf 990910679573102740) (lf 138000118751274) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712130743) (lf 747680006213517334) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 10469720092) (lf 1302667) (lf 1302667)) (node (lf 3959840795) (lf 9150611975841031946284) (lf 3959840795) (lf 3959840795)) (node (lf 1810525) (lf 1130534358689366042) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 7453367404769078444074) (lf 3195157) (lf 3195157))) (node (node (lf 963870385950048390) (lf 117661166649416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377182341) (lf 1053954470104891450) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 675614715594063880) (lf 15772442787) (lf 15772442787)) (lf 3244363)) (node (node (lf 12013854883) (lf 819740900128636956) (lf 12013854883) (lf 12013854883)) (node (lf 1062970472097464516) (lf 9150539933640156676168) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315497005) (lf 8781325796003048243212) (lf 7315497005) (lf 7315497005)) (lf 3539321))) (node (node (node (lf 581639) (lf 123151745236999) (lf 581639) (lf 581639)) (node (lf 35737416605737) (lf 8264961094718503436332) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631447) (lf 137997836664840) (lf 122609976631447) (lf 122609976631447)) (node (lf 893021) (lf 7453232287984164061210) (lf 893021) (lf 893021))) (node (node (lf 3288473609) (lf 15435874344) (lf 3288473609) (lf 3288473609)) (node (lf 3959873583) (lf 8412580088802280210486) (lf 3959873583) (lf 3959873583)) (node (lf 14832738461) (lf 1130534359494672422) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 999917876880851032) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 1035951066443415610) (lf 48933166964805) (lf 48933166964805)) (node (lf 65428391780423) (lf 999873890375434248) (lf 65428391780423) (lf 65428391780423)) (lf 3424599)) (node (node (lf 88859811120685952419553286) (lf 7379562406379015110684) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 1026932871938129996) (lf 7449862223) (lf 7449862223)) (node (lf 7449927759) (lf 7453232280287582666764) (lf 7449927759) (lf 7449927759)) (lf 117656804573195)))) (node (node (node (node (lf 155659) (lf 13690830859) (lf 155659) (lf 155659)) (node (lf 129204227498147) (lf 9150503880653881835548) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107619411) (lf 8634085149367948017748) (lf 6107619411) (lf 6107619411)) (node (lf 13651122103079349665842) (lf 8781650055176219508748) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1269899) (lf 1053952273296474184) (lf 1269899) (lf 1269899)) (node (lf 1515699) (lf 8633941012189639344172) (lf 1515699) (lf 1515699)) (node (lf 123709622509781) (lf 1130488178797658132) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248821441) (lf 12348604448) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403111059) (lf 12214550582) (lf 10403111059) (lf 10403111059)) (node (lf 6644359235) (lf 1035927976699183158) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 1130525565817438282) (lf 1843297) (lf 1843297)) (lf 3522861)) (node (node (lf 6375612447) (lf 128658162139236) (lf 6375612447) (lf 6375612447)) (node (lf 99740291179273090748661770) (lf 954868680159297600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136354878750920) (lf 7453367386077380771848) (lf 136354878750920) (lf 136354878750920)) (lf 3506533))) (node (node (node (lf 1204363) (lf 15435874315) (lf 1204363) (lf 1204363)) (node (lf 11068532865974057410572) (lf 8486511165991677591580) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121510599237843) (lf 1117015860944044122) (lf 121510599237843) (lf 121510599237843)) (node (lf 991351) (lf 792714902975676436) (lf 991351) (lf 991351))) (node (node (lf 7527046280383705464964) (lf 1117015861950873696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107986675685277846) (lf 9150503889449974857772) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 52233044189259) (lf 1130525562327777302) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195149) (lf 972878685722574886) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 109964048269376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 112713432342723) (lf 963880277192015930) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913040483) (lf 828743704423596040) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 10625756967207516225552) (lf 7527046286976412385308) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6241755205) (lf 9150593972437638709312) (lf 6241755205) (lf 6241755205)) (node (lf 129207851638955) (lf 6272559594774731063308) (lf 129207851638955) (lf 129207851638955)) (lf 3482023))) (node (node (node (lf 1122437) (lf 900814488306286603) (lf 1122437) (lf 1122437)) (node (lf 7449468971) (lf 109957203165224) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 138003608412254) (lf 48934106488855) (lf 48934106488855)) (node (lf 1117028512710705334) (lf 7453277321781414592534) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433735) (lf 128653330300956) (lf 1433735) (lf 1433735)) (node (lf 4094124077) (lf 918834384642457654) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 16844898336) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 909828291610361904) (lf 3227927) (lf 3227927))) (node (node (lf 50029859676187) (lf 128656283091016) (lf 50029859676187) (lf 50029859676187)) (node (lf 8412670170696942895236) (lf 1008922871206674490) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604257418382426180) (lf 693629111553441800) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178833)) (node (node (lf 1417379) (lf 8633895967397272535068) (lf 1417379) (lf 1417379)) (node (lf 8707854107422429315212) (lf 1008916274136957000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 828747003226963980) (lf 15906726061) (lf 15906726061)) (lf 3391869))) (node (node (node (lf 9740061023700435124228) (lf 128649974464519) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11215841098488869093392) (lf 918828887084318764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 1130525561388253192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 792718201510559770) (lf 2105595) (lf 2105595))) (node (node (lf 401425) (lf 11543199788) (lf 401425) (lf 401425)) (node (lf 11732417493144888000542) (lf 7527172402059630149686) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 53332690034767) (lf 1130514568553513002) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 999906875724578884) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 14362034262) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 1053967664244621370) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219110) (lf 747672309632122888) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277145)) (node (node (lf 1035923583015338118) (lf 8265006121918684200988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130856783569098) (lf 8486511192379956658252) (lf 130856783569098) (lf 130856783569098)) (node (lf 16040943823) (lf 7453250294686092181516) (lf 16040943823) (lf 16040943823)) (lf 10470121500)))) (node (node (node (node (lf 548883) (lf 14227767307) (lf 548883) (lf 548883)) (node (lf 1053936882281627786) (lf 8634031075386093895708) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916739) (lf 8634112170965712289876) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 7231817312605183361044) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 1053954470104891403) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 8265042159511796252716) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 1130500273425743892) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227907) (lf 107756837699616) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 8634103147273783115830) (lf 14161633475) (lf 14161633475)) (node (lf 6510321697) (lf 5534653800828964536328) (lf 6510321697) (lf 6510321697)) (lf 3260721)) (node (node (lf 253975) (lf 136355146301546) (lf 253975) (lf 253975)) (node (lf 129206509478091) (lf 9150539929242110165056) (lf 129206509478091) (lf 129206509478091)) (node (lf 59930564976683) (lf 909801896486158344) (lf 59930564976683) (lf 59930564976683)) (lf 3457383))) (node (node (node (lf 1597587) (lf 16643981319) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 9150611967044938924060) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510599237829) (lf 8486529217773582450784) (lf 121510599237829) (lf 121510599237829)) (node (lf 974951) (lf 909808493555925012) (lf 974951) (lf 974951))) (node (node (lf 647185) (lf 94568469331996) (lf 647185) (lf 647185)) (node (lf 12953526455) (lf 963864884297777196) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905947) (lf 1130496975293464602) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 909818389160575014) (lf 3326221) (lf 3326221))) (node (node (lf 10256777044239291965446) (lf 12885639232) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125908377182403) (lf 1053952271081603130) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 7969660047360073564168) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 6644097059) (lf 8264916049926136627228) (lf 6644097059) (lf 6644097059)) (node (lf 100344827939107644646129676) (lf 9150639008433912496192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224435015574619766954) (lf 666609715362562060) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506547))) (node (node (node (lf 13221601413) (lf 100059450884107) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 123151745499176) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 1130485978969063432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988264583256) (lf 972859988790263830) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695919) (lf 12885426216) (lf 1695919) (lf 1695919)) (node (lf 4094009373) (lf 1026920777309962294) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 1130496976098770982) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 8781623053369664536624) (lf 3162395) (lf 3162395))) (node (node (lf 85231410240267290920763402) (lf 13690945612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56629748359235) (lf 1117009263874179130) (lf 56629748359235) (lf 56629748359235)) (node (lf 1603345246266892356) (lf 747672307484590088) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3293521)) (node (node (lf 1876101) (lf 918820090991296540) (lf 1876101) (lf 1876101)) (node (lf 647239) (lf 954875277229064268) (lf 647239) (lf 647239)) (node (lf 15906676941) (lf 8191048000041778364428) (lf 15906676941) (lf 15906676941)) (lf 3506557))) (node (node (node (lf 79174032212100) (lf 918839882200645639) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953460911) (lf 1026915279751823404) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 1130485979237498892) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 972878684917268506) (lf 2105565) (lf 2105565))) (node (node (lf 96766755176584) (lf 116559775957036) (lf 96766755176584) (lf 96766755176584)) (node (lf 1441187618913386528) (lf 8412634131997808754742) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338127) (lf 909823889604427824) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 999917870841004102) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 128657222615126) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270277) (lf 7822320312737077985344) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 7231889363602151653384) (lf 16040911015) (lf 16040911015)) (lf 3473755)) (node (node (lf 26940786663433) (lf 9150449837458353291292) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510190609) (lf 8634112166567665778764) (lf 6510190609) (lf 6510190609)) (node (lf 1958125) (lf 792710504929165324) (lf 1958125) (lf 1958125)) (lf 11543085067)))) (node (node (node (node (lf 1138821) (lf 1106010) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 8412679153700431380508) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1035945568885227606) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 765693303332274196) (lf 1859795) (lf 1859795))) (node (node (lf 112710479126669) (lf 1053958868151468043) (lf 112710479126669) (lf 112710479126669)) (node (lf 7986405415) (lf 9150485875051465343020) (lf 7986405415) (lf 7986405415)) (node (lf 136903762026697) (lf 1130534358286712852) (lf 136903762026697) (lf 136903762026697)) (node (lf 3514795) (lf 1071975465952673824) (lf 3514795) (lf 3514795))) (node (node (lf 10182981046450943836164) (lf 14227767354) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55530505150531) (lf 963875879145439290) (lf 55530505150531) (lf 55530505150531)) (node (lf 141302345490649) (lf 7231754255613330292744) (lf 141302345490649) (lf 141302345490649)) (lf 3162431)) (node (node (lf 14966579355) (lf 954848888546983964) (lf 14966579355) (lf 14966579355)) (node (lf 1053955576194228362) (lf 1008911876090445888) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13355938164705535475786) (lf 8781559980984648679432) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3457387))) (node (node (node (lf 872488965) (lf 85765799510027) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 1116987273641295912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573217476) (lf 137997837049864) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798647) (lf 7453178242589612261398) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 109961632350236) (lf 1187975) (lf 1187975)) (node (lf 4094124075) (lf 1053936877918961708) (lf 4094124075) (lf 4094124075)) (node (lf 12765570287955625000986) (lf 137999044624410) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260687) (lf 7453277332776530870314) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 128655746220096) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377215173) (lf 112156226453562) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772475619) (lf 6124994647185017716744) (lf 15772475619) (lf 15772475619)) (lf 3293511)) (node (node (lf 1400995) (lf 9150359765465805717532) (lf 1400995) (lf 1400995)) (node (lf 121509793849485) (lf 9150503904843137646664) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315742797) (lf 8781316788803793485836) (lf 7315742797) (lf 7315742797)) (lf 3424633))) (node (node (node (lf 1105927) (lf 105557411708939) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 7379517379178834346028) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 1130496974085505032) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956054201) (lf 84667093221402) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214731789) (lf 14362001448) (lf 2214731789) (lf 2214731789)) (node (lf 4362526767) (lf 7379562420672666271798) (lf 4362526767) (lf 4362526767)) (node (lf 15101305037) (lf 1130511269750145062) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 118759604551750) (lf 3293467) (lf 3293467))) (node (node (lf 711654513434574986) (lf 128656551526476) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768226848774) (lf 126450683035706) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941733) (lf 882780298318970888) (lf 1941733) (lf 1941733)) (lf 3424597)) (node (node (lf 56628540153895) (lf 1026906483658801180) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 8634031101774372962380) (lf 6375989323) (lf 6375989323)) (node (lf 7449960551) (lf 882782497342226444) (lf 7449960551) (lf 7449960551)) (lf 3441023))) (node (node (node (lf 109960827576454) (lf 105559156588555) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466419) (lf 7379562415175108132908) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1130496974353940492) (lf 53332287348809) (lf 53332287348809)) (node (lf 974943) (lf 101166210138144) (lf 974943) (lf 974943))) (node (node (lf 1812127763) (lf 125355869110316) (lf 1812127763) (lf 1812127763)) (node (lf 17181450424) (lf 954863182601158710) (lf 17181450424) (lf 17181450424)) (node (lf 123710025162959) (lf 138001863196740) (lf 123710025162959) (lf 123710025162959)) (lf 3195179)) (node (node (lf 120956816408724) (lf 15435874394) (lf 120956816408724) (lf 120956816408724)) (node (lf 118760746287240) (lf 7822338327135587500096) (lf 118760746287240) (lf 118760746287240)) (node (lf 1108016365720846502) (lf 7231916385199915925512) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375457)) (node (node (lf 1400875) (lf 8486403079600620503068) (lf 1400875) (lf 1400875)) (node (lf 1513252360850833424) (lf 9150548947436481200212) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2105521) (lf 999900281742016524) (lf 2105521) (lf 2105521)) (lf 1105978))))) (node (node (node (node (node (lf 286725) (lf 12885426187) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 8412634117704157593628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 1117009263874228308) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 1071933684510670860) (lf 974931) (lf 974931))) (node (node (lf 352267) (lf 918844280247222283) (lf 352267) (lf 352267)) (node (lf 1466515) (lf 8265006130714777223212) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 1130525561656688652) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 909820588183601184) (lf 17249018049) (lf 17249018049))) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (node (lf 5033730115) (lf 9150548930943806783542) (lf 5033730115) (lf 5033730115)) (node (lf 123160269275294) (lf 138003205521478) (lf 123160269275294) (lf 123160269275294)) (lf 3391789)) (node (node (lf 2214846491) (lf 128657893703776) (lf 2214846491) (lf 2214846491)) (node (lf 58829979639883) (lf 8486421113790339317824) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040037) (lf 972878683709308936) (lf 2040037) (lf 2040037)) (lf 3391845))) (node (node (node (lf 1204359) (lf 15301640203) (lf 1204359) (lf 1204359)) (node (lf 11068532865974057410602) (lf 1053928081825939484) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 102762974708232082422267924) (lf 1026943867054456922) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958565) (lf 747678906701889556) (lf 958565) (lf 958565))) (node (node (lf 112711552966797) (lf 125351037190155) (lf 112711552966797) (lf 112711552966797)) (node (lf 100617327796375) (lf 8412634126500250615852) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117012018962530504) (lf 1130500273559961622) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293449) (lf 882806693175001126) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 15435874362) (lf 117108525670533) (lf 117108525670533)) (node (lf 55530505150469) (lf 1053947873035026490) (lf 55530505150469) (lf 55530505150469)) (node (lf 140752589668568) (lf 666607513789169672) (lf 140752589668568) (lf 140752589668568)) (lf 3350935)) (node (node (lf 10625612834976808796176) (lf 774704901707366428) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6241755211) (lf 8412724209487914467392) (lf 6241755211) (lf 6241755211)) (node (lf 130307900137643) (lf 5682263784414951669772) (lf 130307900137643) (lf 130307900137643)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 1008892087498440732) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 128649974464552) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 138001863581764) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7453232285785140805654) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433739) (lf 123155772080156) (lf 1433739) (lf 1433739)) (node (lf 3959775259) (lf 8634112148975479734316) (lf 3959775259) (lf 3959775259)) (node (lf 6510321755) (lf 137999849668640) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 909820588183830570) (lf 3227925) (lf 3227925))) (node (node (lf 963870386419851398) (lf 13422510152) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8412670172896167502018) (lf 1117004865827602490) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8634112179769926238370) (lf 7453160220494521352200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293515)) (node (node (lf 15235080355) (lf 8264961085922410414108) (lf 15235080355) (lf 15235080355)) (node (lf 990904631520952460) (lf 963880277460566088) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941739) (lf 693631310576697356) (lf 1941739) (lf 1941739)) (lf 3187075))) (node (node (node (lf 1122439) (lf 125351036928011) (lf 1122439) (lf 1122439)) (node (lf 26941055115281) (lf 8412535047308448284716) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804653068439) (lf 909801899371872264) (lf 135804653068439) (lf 135804653068439)) (node (lf 892989) (lf 828755800259641370) (lf 892989) (lf 892989))) (node (node (lf 139273) (lf 15704342568) (lf 139273) (lf 139273)) (node (lf 483383) (lf 8486367065097252634678) (lf 483383) (lf 483383)) (node (lf 1008927826794610844) (lf 1130500274902138922) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277089) (lf 1071975470918910040) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 125358553464916) (lf 18143888236565) (lf 18143888236565)) (node (lf 40136939708425) (lf 1053965465221333050) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 1071931485487104008) (lf 61029808136231) (lf 61029808136231)) (lf 3490135)) (node (node (lf 88859811120685952352403462) (lf 7527136358968959959068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 1035940071327088716) (lf 14966972619) (lf 14966972619)) (node (lf 7449927727) (lf 8191102043237306908684) (lf 7449927727) (lf 7449927727)) (lf 123154362793995)))) (node (node (node (node (lf 286731) (lf 13691347020) (lf 286731) (lf 286731)) (node (lf 783720904639398026) (lf 7896161312436369653788) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151123) (lf 9150593983432754987092) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 675621312663830548) (lf 2056439) (lf 2056439))) (node (node (lf 1400971) (lf 112156226453515) (lf 1400971) (lf 1400971)) (node (lf 1466517) (lf 9150449846254446313516) (lf 1466517) (lf 1466517)) (node (lf 119311441764553) (lf 137998641659924) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162371) (lf 111063023042592) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (node (lf 13624713411) (lf 1116992771199811638) (lf 13624713411) (lf 13624713411)) (node (lf 6510338137) (lf 1130534361910591562) (lf 6510338137) (lf 6510338137)) (lf 3178801)) (node (node (lf 2080595991) (lf 136354743648356) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385855918090) (lf 8265096213702441074752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1925227) (lf 7969876220142187741192) (lf 1925227) (lf 1925227)) (lf 3539301))) (node (node (node (lf 1335435) (lf 15436177510) (lf 1335435) (lf 1335435)) (node (lf 11879686315) (lf 8634085118581622439964) (lf 11879686315) (lf 11879686315)) (node (lf 119311307530437) (lf 1117018059967332442) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 7453277320681902964756) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980976582794) (lf 1053967664244621323) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076626847213796245654) (lf 954857685043019820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 1130534358420930582) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 999900283486847014) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 112163071557696) (lf 1237015) (lf 1237015)) (node (lf 117111478853827) (lf 109957203165242) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 7231790284410349322248) (lf 7181475939) (lf 7181475939)) (lf 3195205)) (node (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 7315497029) (lf 8486529200181396406336) (lf 7315497029) (lf 7315497029)) (node (lf 9224444023324234498250) (lf 6493920523659648335884) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3359091))) (node (node (node (lf 13221568645) (lf 918828891312324652) (lf 13221568645) (lf 13221568645)) (node (lf 385063) (lf 1117002666804314152) (lf 385063) (lf 385063)) (node (lf 47834326425623) (lf 1130480481410842632) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 909828289865531414) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 136349911810076) (lf 1695879) (lf 1695879)) (node (lf 4094124061) (lf 954863182198292534) (lf 4094124061) (lf 4094124061)) (node (lf 6510321749) (lf 138002265882656) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 972878686393663536) (lf 3277079) (lf 3277079))) (node (node (lf 50029725442067) (lf 136352864600136) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670172895966150788) (lf 1026937269984591930) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603345246266892386) (lf 693629114103578632) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3211601)) (node (node (lf 1876131) (lf 9150404801462079504412) (lf 1876131) (lf 1876131)) (node (lf 1062970472097415308) (lf 9150593976835685220424) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941733) (lf 7231817308207136849932) (lf 1941733) (lf 1941733)) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 128652189450298) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 954857684640153644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108004270019068054) (lf 1130534357481406472) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056429) (lf 7453277323980437848090) (lf 2056429) (lf 2056429))) (node (node (lf 9731940489) (lf 105564659515436) (lf 9731940489) (lf 9731940489)) (node (lf 1581121) (lf 7896107283534492270646) (lf 1581121) (lf 1581121)) (node (lf 6510338139) (lf 1130525563669954602) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 7969903274725300846660) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 123159664394326) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973286981) (lf 1117018059967332410) (lf 5973286981) (lf 5973286981)) (node (lf 16040911075) (lf 7453232278088559411208) (lf 16040911075) (lf 16040911075)) (lf 3359067)) (node (node (lf 1035927981061849222) (lf 8412580074508629049372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510207053) (lf 8634085144969901506636) (lf 6510207053) (lf 6510207053)) (node (lf 16040943791) (lf 8191120057635816423436) (lf 16040943791) (lf 16040943791)) (lf 1105960)))) (node (node (node (node (lf 548899) (lf 14228217940) (lf 548899) (lf 548899)) (node (lf 1053937981793255562) (lf 9150539909450900865052) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 9150621005030519259220) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 693635711173345300) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 1053954472319729740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691405351) (lf 8412616112101741101100) (lf 3691405351) (lf 3691405351)) (node (lf 136903762043081) (lf 137998641971220) (lf 136903762043081) (lf 136903762043081)) (node (lf 3252619) (lf 111055641034784) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 12885426234) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235375299) (lf 8634112154473037873206) (lf 15235375299) (lf 15235375299)) (node (lf 6510288929) (lf 5682227753418909384712) (lf 6510288929) (lf 6510288929)) (lf 3309873)) (node (node (lf 6375596055) (lf 774704900767809564) (lf 6375596055) (lf 6375596055)) (node (lf 129206375243971) (lf 963875879414054976) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076801099) (lf 972852292208869384) (lf 61030076801099) (lf 61030076801099)) (lf 3359083))) (node (node (node (lf 1597603) (lf 16644104312) (lf 1597603) (lf 1597603)) (node (lf 11879686285) (lf 9150638988642703196188) (lf 11879686285) (lf 11879686285)) (node (lf 121510599237781) (lf 9150612004428334268512) (lf 121510599237781) (lf 121510599237781)) (node (lf 974935) (lf 972858889278636052) (lf 974935) (lf 974935))) (node (node (lf 647199) (lf 100066027552796) (lf 647199) (lf 647199)) (node (lf 16711622839) (lf 8265105209906579554348) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1130500273828397082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 972868784883286054) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279781031942) (lf 123158187999296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111747322053) (lf 1117002666804314170) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 8191020976244990836744) (lf 15504023779) (lf 15504023779)) (lf 3211591)) (node (node (lf 3422904355) (lf 8412490002516081475612) (lf 3422904355) (lf 3422904355)) (node (lf 121509793849541) (lf 8412634141893413404744) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444022773874507946) (lf 7453151215494289850380) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3252619))) (node (node (node (lf 1220741) (lf 864791188308672523) (lf 1220741) (lf 1220741)) (node (lf 11879702695) (lf 136347495645224) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 1130488177992351752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307144792) (lf 747682203089240090) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7600842271574581133446) (lf 13422362664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362559543) (lf 1035927976698921014) (lf 4362559543) (lf 4362559543)) (node (lf 6241820701) (lf 1130500274633703462) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 107764488126532) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 123158993305676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630687899719) (lf 1008923970718318650) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 765686706262507528) (lf 1876195) (lf 1876195)) (lf 3342673)) (node (node (lf 125355869618308) (lf 954848888547131420) (lf 125355869618308) (lf 125355869618308)) (node (lf 778319) (lf 8265096220299510841420) (lf 778319) (lf 778319)) (node (lf 15906676909) (lf 8781343810401557757964) (lf 15906676909) (lf 15906676909)) (lf 3359103))) (node (node (node (lf 900799099506311300) (lf 918839886428602432) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460909) (lf 1035922479140782124) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348821) (lf 1130488178260787212) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 999900282681540634) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 117659287601196) (lf 1204243) (lf 1204243)) (node (lf 141300197695665) (lf 8486421108292781178934) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376087639) (lf 1130514568956166192) (lf 6376087639) (lf 6376087639)) (node (lf 3424553) (lf 8781623067663315697738) (lf 3424553) (lf 3424553))) (node (node (lf 121506572230797) (lf 136353804124246) (lf 121506572230797) (lf 121506572230797)) (node (lf 119310502109321) (lf 900825484630753344) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 765686708141637640) (lf 16577781927) (lf 16577781927)) (lf 3490139)) (node (node (lf 162730942472230) (lf 7527172387765978988572) (lf 162730942472230) (lf 162730942472230)) (node (lf 6510157841) (lf 9150621000632472748108) (lf 6510157841) (lf 6510157841)) (node (lf 2105583) (lf 7453277316283856453644) (lf 2105583) (lf 2105583)) (lf 11543863340)))) (node (node (node (node (lf 1204357) (lf 15033491552) (lf 1204357) (lf 1204357)) (node (lf 59926672416811) (lf 8486466129995403804700) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076869) (lf 1117010363385856086) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859763) (lf 882786895388737556) (lf 1859763) (lf 1859763))) (node (node (lf 112711552868493) (lf 1008923970718318603) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633159703) (lf 7822338316140471222316) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 1130488178931875862) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 828755801064947750) (lf 3178761) (lf 3178761))) (node (node (lf 10537312403) (lf 14362001466) (lf 10537312403) (lf 10537312403)) (node (lf 46734412161093) (lf 105559156588602) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 630578719320277000) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211583)) (node (node (lf 14966579351) (lf 85767947091996) (lf 14966579351) (lf 14966579351)) (node (lf 1053954476615417994) (lf 1026926274868363328) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13355938164705535475754) (lf 8191327221019652587528) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3506539))) (node (node (node (lf 1409359877) (lf 85771235573788) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 112155286781992) (lf 1433647) (lf 1433647)) (node (lf 990910679573217428) (lf 137998105485324) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986667575) (lf 82468069965846) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 112160655638556) (lf 1302673) (lf 1302673)) (node (lf 4094124059) (lf 8412724198492798189612) (lf 4094124059) (lf 4094124059)) (node (lf 12765570287955624935450) (lf 1130514567479771162) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293455) (lf 909828291207708714) (lf 3293455) (lf 3293455))) (node (node (lf 118209782210711) (lf 136352327729216) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111478853765) (lf 1008918473160097850) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007363) (lf 6493929528659879837704) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 1466531) (lf 819740897981153308) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 7896161336625625464904) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742765) (lf 5682272791614206427148) (lf 7315742765) (lf 7315742765)) (lf 3449251))) (node (node (node (lf 73735) (lf 116557561364538) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 7527091331768779194412) (lf 16040452263) (lf 16040452263)) (node (lf 135804653084887) (lf 1130500272620437512) (lf 135804653084887) (lf 135804653084887)) (node (lf 16711884985) (lf 909811792090497050) (lf 16711884985) (lf 16711884985))) (node (node (lf 3288473613) (lf 737320) (lf 3288473613) (lf 3288473613)) (node (lf 532535) (lf 7822284278442500816950) (lf 532535) (lf 532535)) (node (lf 15101304989) (lf 137999849930790) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 122058139484230) (lf 3375389) (lf 3375389))) (node (node (lf 86871888846986) (lf 136353133035596) (lf 86871888846986) (lf 86871888846986)) (node (lf 98531217821735768159698950) (lf 128649974726714) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876165) (lf 74771488571400) (lf 1876165) (lf 1876165)) (lf 3473749)) (node (node (lf 88858040197222780681601030) (lf 1035913683047759900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 9150539935839179931724) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833871) (lf 76970511826956) (lf 61030076833871) (lf 61030076833871)) (lf 1105931))) (node (node (node (lf 109960827576452) (lf 1008911876090232843) (lf 109960827576452) (lf 109960827576452)) (node (lf 3959873587) (lf 7527136367765052981292) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 792710508083281932) (lf 66526963769431) (lf 66526963769431)) (node (lf 909407) (lf 91264163037216) (lf 909407) (lf 909407))) (node (node (lf 3422740499) (lf 128654404042796) (lf 3422740499) (lf 3422740499)) (node (lf 17181450416) (lf 8265096208204882935862) (lf 17181450416) (lf 17181450416)) (node (lf 123710025162911) (lf 1130522266879852612) (lf 123710025162911) (lf 123710025162911)) (lf 3244331)) (node (node (lf 120956816408716) (lf 15704342618) (lf 120956816408716) (lf 120956816408716)) (node (lf 1663051) (lf 7896125303430559924288) (lf 1663051) (lf 1663051)) (node (lf 1892581) (lf 792708305905909768) (lf 1892581) (lf 1892581)) (lf 3440993)) (node (node (lf 58827026571307) (lf 9150485866255372320796) (lf 58827026571307) (lf 58827026571307)) (node (lf 1513262256589733904) (lf 1008922871206723668) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 140753462198448) (lf 7969876222341210996748) (lf 140753462198448) (lf 140753462198448)) (lf 475147))))) (node (node (node (node (node (lf 548869) (lf 13422878792) (lf 548869) (lf 548869)) (node (lf 90068884532267570048622602) (lf 8486421093999130017820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 8191264172823892541452) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 954873077803057163) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 8412580083304722071596) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 1130534357749841932) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105569) (lf 96761721258016) (lf 2105569) (lf 2105569))) (node (node (lf 10403094675) (lf 112162400469046) (lf 10403094675) (lf 10403094675)) (node (lf 5033746499) (lf 1008906378532306998) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 138003608223814) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440941)) (node (node (lf 2214846487) (lf 136354475212896) (lf 2214846487) (lf 2214846487)) (node (lf 58829979607107) (lf 8633995066380284166208) (lf 58829979607107) (lf 58829979607107)) (node (lf 1876169) (lf 999900281473581064) (lf 1876169) (lf 1876169)) (lf 3424613))) (node (node (node (lf 1335431) (lf 15301959780) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 1116978477548650524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726246480931749908) (lf 1035951066443415642) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958549) (lf 7453232284685629177876) (lf 958549) (lf 958549))) (node (node (lf 6346382602072256233604) (lf 128649974726667) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 828762948696850582) (lf 8486421102795223040044) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1117015867454570696) (lf 137998776188950) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326217) (lf 101166210400294) (lf 3326217) (lf 3326217))) (node (node (lf 14295474325) (lf 15704342586) (lf 14295474325) (lf 14295474325)) (node (lf 97926090784102505085681668) (lf 1116998268757737530) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589652184) (lf 6124985639985762959368) (lf 140752589652184) (lf 140752589652184)) (lf 3522881)) (node (node (lf 10625756950164884652048) (lf 7084324429206577840156) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5167996941) (lf 8486511185782886891584) (lf 5167996941) (lf 5167996941)) (node (lf 131407411962027) (lf 666609712812425228) (lf 131407411962027) (lf 131407411962027)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 125351036780555) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 136347495383080) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 16845283398) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 7453250300183650320406) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 125354795368476) (lf 1695883) (lf 1695883)) (node (lf 11584825526706189451290) (lf 864791188308705334) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241869909) (lf 138000118136864) (lf 6241869909) (lf 6241869909)) (node (lf 3277077) (lf 8191264189316566958122) (lf 3277077) (lf 3277077))) (node (node (lf 7896026205551422750854) (lf 123158724870216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7822338331541218279556) (lf 963886874261880890) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 7969669054559328321544) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 12013887651) (lf 8412535038512355262492) (lf 12013887651) (lf 12013887651)) (node (lf 1062962225558880396) (lf 8265105225299742343240) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726117) (lf 6125012663782550487052) (lf 15906726117) (lf 15906726117)) (lf 3219847))) (node (node (node (lf 1237127) (lf 126452897726522) (lf 1237127) (lf 1237127)) (node (lf 35737416572945) (lf 8633895976193365557292) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568621101266) (lf 1130514566271811592) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 761917) (lf 7453250302382673575962) (lf 761917) (lf 761917))) (node (node (lf 3288604689) (lf 16643981352) (lf 3288604689) (lf 3288604689)) (node (lf 483375) (lf 8633941017687197483062) (lf 483375) (lf 483375)) (node (lf 1826911) (lf 1130511270018580522) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 1071978769453793374) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236557) (lf 128657088397396) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973286983) (lf 1117015860944044090) (lf 5973286983) (lf 5973286983)) (node (lf 65427854647335) (lf 828753600028393480) (lf 65427854647335) (lf 65427854647335)) (lf 3178841)) (node (node (lf 127005875298467) (lf 7822284264148849655836) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 1053954470105006156) (lf 16040714443) (lf 16040714443)) (node (lf 13503516619794991923246) (lf 828755799320117260) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10470088732)))) (node (node (node (node (lf 548875) (lf 14227767303) (lf 548875) (lf 548875)) (node (lf 8633859947400709554314) (lf 954848888949997596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107586579) (lf 8486529211176512684116) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 6125012668180596998164) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 1026932871938015243) (lf 1663115) (lf 1663115)) (node (lf 1515669) (lf 7527172396562072010796) (lf 1515669) (lf 1515669)) (node (lf 136903762043093) (lf 1130494775867523092) (lf 136903762043093) (lf 136903762043093)) (node (lf 3187075) (lf 118759604551712) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (node (lf 14161584323) (lf 8412724203990356328502) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1130534363252768862) (lf 53332690018337) (lf 53332690018337)) (lf 3211569)) (node (node (lf 253979) (lf 128658296356966) (lf 253979) (lf 253979)) (node (lf 99740291233317385788735498) (lf 8412670166292385923136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084363) (lf 8191237149027105013768) (lf 61030211084363) (lf 61030211084363)) (lf 3359079))) (node (node (node (lf 1597579) (lf 15704580202) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 9150593952646429409308) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 1053968763756265562) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 101165002440724) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980775231620) (lf 1117018060974129252) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107986675685179542) (lf 8265096202707324796972) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398212635) (lf 137999044313114) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260685) (lf 1071957877524906022) (lf 3260685) (lf 3260685))) (node (node (lf 10256632915856606773254) (lf 116561118134336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289283) (lf 1008916274136809530) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 666607516339306504) (lf 6778806339) (lf 6778806339)) (lf 3227973)) (node (node (lf 2886000675) (lf 7895981168451274506268) (lf 2886000675) (lf 2886000675)) (node (lf 5167947789) (lf 8634103152771341254720) (lf 5167947789) (lf 5167947789)) (node (lf 9224444023324234498218) (lf 828743704692031500) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 1026915282369413164) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 116554273030184) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 666607519493423112) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583256) (lf 972878684648833046) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433759) (lf 11543085096) (lf 1433759) (lf 1433759)) (node (lf 4362575917) (lf 100061598400566) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 138003608223776) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 882802288686039088) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 116561923440716) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172896167501956) (lf 1035944469373550650) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603340847750594628) (lf 7453178234893030866952) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3244369)) (node (node (lf 1417349) (lf 864776894657544220) (lf 1417349) (lf 1417349)) (node (lf 1695823) (lf 8486529204579442917448) (lf 1695823) (lf 1695823)) (node (lf 1941709) (lf 693631313126834188) (lf 1941709) (lf 1941709)) (lf 3441021))) (node (node (node (lf 79791760605864921497911300) (lf 900825487650652224) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215908654132681310224) (lf 94564040261676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108007568621101206) (lf 666609718516678668) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2056413) (lf 101165405093914) (lf 2056413) (lf 2056413))) (node (node (lf 11879456909) (lf 109962706092076) (lf 11879456909) (lf 11879456909)) (node (lf 4362575905) (lf 9150485880549023481910) (lf 4362575905) (lf 4362575905)) (node (lf 6510338135) (lf 1130534359763107882) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 8191327254005001420868) (lf 3260711) (lf 3260711))) (node (node (lf 51129505521677) (lf 125358687682646) (lf 51129505521677) (lf 51129505521677)) (node (lf 4899512329) (lf 1053968763756265530) (lf 4899512329) (lf 4899512329)) (node (lf 15504007335) (lf 7969741112153366380552) (lf 15504007335) (lf 15504007335)) (lf 3391835)) (node (node (lf 1035927981531652230) (lf 8486367050803601473564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6510207049) (lf 8634103159368411021388) (lf 6510207049) (lf 6510207049)) (node (lf 16040911055) (lf 8781415867995595816972) (lf 16040911055) (lf 16040911055)) (lf 1138728)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362001415) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 963856088204754972) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1008923970718351446) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 7453178241490100633620) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 116554273030155) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239992635415) (lf 8486403088396713525292) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622493385) (lf 1130514567077117972) (lf 123709622493385) (lf 123709622493385)) (node (lf 3318163) (lf 999910174259494944) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 13422362682) (lf 1220629) (lf 1220629)) (node (lf 1017928978064244931) (lf 900825483422728250) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 12986944728738600517664) (lf 630578716770140168) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326257)) (node (node (lf 778271) (lf 85765799608348) (lf 778271) (lf 778271)) (node (lf 927853687049044106) (lf 8265105220901695832128) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 999873890375745544) (lf 61030076604459) (lf 61030076604459)) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 16643981323) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 94561892663336) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 9150621011627589025888) (lf 119311307415701) (lf 119311307415701)) (node (lf 974903) (lf 1071938082557181972) (lf 974903) (lf 974903))) (node (node (lf 81605370723245044590002182) (lf 10469457948) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711688377) (lf 1008900880974168108) (lf 16711688377) (lf 16711688377)) (node (lf 50033349713947) (lf 138001058578458) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 8191264187117543702566) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 125357211287616) (lf 100615985488019) (lf 100615985488019)) (node (lf 125907840344261) (lf 954875276826345530) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772459235) (lf 8781316786604770230280) (lf 15772459235) (lf 15772459235)) (lf 3227975)) (node (node (lf 6644129827) (lf 8486276978811053899804) (lf 6644129827) (lf 6644129827)) (node (lf 130305886871749) (lf 8486421118188385828936) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 7969660049559096819724) (lf 1941613) (lf 1941613)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 1026920777309929483) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 1117015860944044072) (lf 16040468655) (lf 16040468655)) (node (lf 103367511405016791359471638) (lf 137997836353544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130777) (lf 765696601867157530) (lf 16712130777) (lf 16712130777))) (node (node (lf 1187857) (lf 13690830888) (lf 1187857) (lf 1187857)) (node (lf 4362559535) (lf 1053942375476838454) (lf 4362559535) (lf 4362559535)) (node (lf 6241755165) (lf 101166210785318) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 972885284000301124) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 125358016593996) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98530627489893313900199942) (lf 123151745499194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789637) (lf 792708304429383688) (lf 15369789637) (lf 15369789637)) (lf 3375445)) (node (node (lf 1368103) (lf 85767947239452) (lf 1368103) (lf 1368103)) (node (lf 909391) (lf 8412670172889455689804) (lf 909391) (lf 909391)) (node (lf 15906480301) (lf 747674506507845644) (lf 15906480301) (lf 15906480301)) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 954868679756480523) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460881) (lf 1053936877918699564) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603593) (lf 137998104789004) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754267504860) (lf 882790194058133530) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1543675923) (lf 11543461932) (lf 1543675923) (lf 1543675923)) (node (lf 12953518256) (lf 8633995060882726027318) (lf 12953518256) (lf 12953518256)) (node (lf 6376087631) (lf 1130525564072607792) (lf 6376087631) (lf 6376087631)) (lf 3457321)) (node (node (lf 121506572181645) (lf 15033172058) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495625) (lf 8265042170506912530496) (lf 13490495625) (lf 13490495625)) (node (lf 131407143526567) (lf 7453250292487068925960) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 162730472685576) (lf 900805693421453340) (lf 162730472685576) (lf 162730472685576)) (node (lf 1513262256589733960) (lf 963886874530332756) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 1958065) (lf 909828289194442764) (lf 1958065) (lf 1958065)) (lf 12214919222)))) (node (node (node (node (lf 1335429) (lf 15033171979) (lf 1335429) (lf 1335429)) (node (lf 33538124898317) (lf 1008892084881145884) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972254741) (lf 8412724221582542372950) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 81368558338068) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 1026938369496236039) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957911) (lf 7896125292435443646508) (lf 101717107957911) (lf 101717107957911)) (node (lf 9150593986187843240136) (lf 137998775877654) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3211529) (lf 7453250308979743342630) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 737338) (lf 117108525670547) (lf 117108525670547)) (node (lf 55530505183301) (lf 1008911876090232890) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709958095064) (lf 7453115184498247565320) (lf 123709958095064) (lf 123709958095064)) (lf 3244351)) (node (node (lf 122056462254230) (lf 1008892084880736284) (lf 122056462254230) (lf 122056462254230)) (node (lf 1053955576127045770) (lf 1035933474257322048) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164705535279146) (lf 8781623031379431981064) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3162479))) (node (node (node (lf 4630585349) (lf 864776894657298443) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 116553870164008) (lf 3288719403) (lf 3288719403)) (node (lf 972894631594852500) (lf 137999045009434) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130791) (lf 909809593067241494) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 116558702215196) (lf 1433745) (lf 1433745)) (node (lf 33539064422427) (lf 8634085127377715462188) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765561280206010400794) (lf 1130522264061280282) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326223) (lf 972878685991010346) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 112163608428616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125908377247941) (lf 1026932871938015290) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 828744803935240200) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 1859747) (lf 7379517370382741323804) (lf 1859747) (lf 1859747)) (node (lf 121509793800333) (lf 8265096218100487585864) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 6272568601973985820684) (lf 7315693645) (lf 7315693645)) (lf 3473785))) (node (node (node (lf 188423) (lf 117653516009483) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 7822239236948668891180) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 138001058430984) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153058410315055288) (lf 828753601236353050) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 139277) (lf 15033172008) (lf 139277) (lf 139277)) (node (lf 532527) (lf 864791190053584950) (lf 532527) (lf 532527)) (node (lf 14832804045) (lf 1130514568285077542) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 972888582535184458) (lf 3178785) (lf 3178785))) (node (node (lf 85772310036618) (lf 117661971955796) (lf 85772310036618) (lf 85772310036618)) (node (lf 1646665) (lf 136347495645242) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 909801896485847048) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 88859811084653856798556166) (lf 1053928081825677340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 963882476483821644) (lf 6375989319) (lf 6375989319)) (node (lf 7449960527) (lf 909804095509102604) (lf 7449960527) (lf 7449960527)) (lf 9060024331))) (node (node (node (lf 1138699) (lf 1026926274868150283) (lf 1138699) (lf 1138699)) (node (lf 3691405347) (lf 7822284272944942678060) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882121) (lf 1130500272888872972) (lf 66526426882121) (lf 66526426882121)) (node (lf 210014640652382) (lf 909818389160312864) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5570224147) (lf 136350985551916) (lf 5570224147) (lf 5570224147)) (node (lf 140750441873584) (lf 8412670160794827784246) (lf 140750441873584) (lf 140750441873584)) (node (lf 123160269340878) (lf 1130525565414785092) (lf 123160269340878) (lf 123160269340878)) (lf 3260715)) (node (node (lf 990878240020267148) (lf 16643981402) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50032947060803) (lf 918839883140268096) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040039) (lf 7969786148149640167432) (lf 2040039) (lf 2040039)) (lf 3490145)) (node (node (lf 58826892337187) (lf 7822338307344378200092) (lf 58826892337187) (lf 58826892337187)) (node (lf 1513262256589701136) (lf 1026937269984641108) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 958563) (lf 8191237151226128269324) (lf 958563) (lf 958563)) (lf 1138746))))))
set_option maxRecDepth 524288 in
private def p32744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2da7d5c2c5016e3eac0a9509787aa11be05b83ff08de1ad2361c03d00ba03840b2806d0d86046284ac0e11989424e07c80f719623e046505091858a3392847c08d20bd42360778278a1171984046906ea113058c0d25087a02e0692842c2c502a5420e80a86aca10303ec097507f858a080a83ec4c5081613a425d507b80d23dd283cd04b03ea1bdc3df504b8c46412a0aec08b0cde095413c80bd01de05747b88107030141de167826305e541be1298214a0bf198482f5063a0a2418c159906e8e331f3438c507580ba03840c381a5025e41ce7e786e2a0e31e9437f506f996e3e0482886190c1a0aaa81ec065207941b639b8358996f418c82886190c1a32dc15982aa996f418c82886190c1a32dc15982a8996f41441508cb6a0d71d5439286b2a0d3025438087770d61419e077823504f1419604480ef046a3ffa831c66120c11a5e34b8754a0c3249c16c893aa0bf070412c8214a0bb19f4656505b84aa07a282cc65120af19a43dc87cd0f951bde3d586f69efb02dc7be806ca0ab007402390538302057a828d04d0cc20b94488504f817a03247e9469b8d361d7a7bac2551ee93d367a68516a09319bc06780bd209209e2826c661124d412e3158650a09308d40c050478fb21dbe3e6876e8f771ef43dd50458d7a02da329c6230c56194c20384c70f72108c3acc7cd0eb140f60788fd2a0770bb4330903d2075410e3308a7705b22a2a820ccc3207f19f4660503d85ca198416c8ae6a0770b7456b50398116198410982110062033c7b84f8183323e0281bc08b020e05cc0af46c38d861f1c34f50359966165c65e50338cda17f2813c04b204d140e2818c54a06308fc1208cd2a05f0fa4282502d87be3372815c0ed1fe940a605e80c31ef1322e8148c8b18e2059463a4c8b82da059c6455029991a32bc0b58c76a04f0194330807300f203042c085f0a04b0a3c6285023851e05ea7e3cfc72043018435d86ef016e178c0f2501f816e3ea437d46f98f8a1be27a4c04b1e9140760d7856503c9406e3da86eca03304bc65150178dc640563da86a0a00f01840f99006a027165c66f501181da01ca807c3e119b9403602f80b71f9604d2805c445089e14246705009861a0f32803c03d00d5401666f85651a05400e3e386aa9eff3dfc13550019962159465d4f158c1619a478a87ac9f2715343058f930f053ffe02880a69ffb1f1c37d4ffb830a059c05b80971ff31ad43e286a89fef014c0554ff58112011c0534ff380ce01d43378047009205fa7e1c3dd07c2340a34cc73d0d2f02dc34c86be8d1f1ba4378868f0d2e1a7439d8fc29fe31ae405b4695816e1ad435c868f0d2a1a7439b8fc39f8601ba7f7c303016e0d6435c8fed8f6a1cda7f5c23104213fa6030806319b93f9e0d682149fcb06bc0ef4fe3860e113c1ae4fe1806208527efc3e119e13f76365812e9fb703ec7e44fd980d6000c0974fd78cda19ac2fe4fd58f8e1c3a7e9c04900e53f467e580b69f933f2405b4fcf8f6a1b2a7e6c06900e53f2e36587b50d713f2635d8fc79e8204ba7e2c0b70d7a09b438ac6970e293f0e00383589f83020c0428cb29f7f1f143644fbd816e3df67be869c9f771e9436c4fb985da06927dbc46702813e6e7cd86e89f6b1f143744fb38f8e1b527d8c1bb04293ebe3e287329f5b0f4c0318191016e1ad435c868f0d2a1d2c39b83f909d20d5a7d5c6d51f531f1c35b4fa78dbe069a7d2cf7d0dbd3e8e045815c9ef73dec0b38089190d3e8605e82789f3f1b343d286ee9f3b04bc03586c91f371f1434e4f9982323e5e3708f958f8e1b0a7c9c7d70f593cee0478f3a9f231a5c3784f8f808e01ca7c6c7d91f171f343cb4f8981d206927c3c6f1016e1a5c35e4f8586ea3dca7c0c08b1f013e0e0d781dc9f03042c0b04f7f816e1c347bec7c50d693dee0b1816502ce326c6438f79809e029a7bbc3df1a113dd60dc81e89ee7019403c4f71811605827b7c3351edb137c21d41c5891e197a0e1c1c3038a18827a7c4e31e9d1a6e34d87c09ed718b432746398c720d542294f6985020a427b2c6431ec93d9e32186811ecb0ad432f4f63837a00da7b0c1bb00a207527afc41109c23d76093843c9eb7173c33b475b8f7a1d6a7acc7570edb1f5c3b64f578eda1f5c3db47b18976182c3b887bd0f611d863eb87609eab09dc13980d49ea717cc33b4f51806200cc2a24f4f813605f27a6c7bb0f7a1df27a5c06501e201ca7a4c06506f201e27a3c6e90f8a1c327a2c0bd0182141238dc7c50e353d0e39c8f418f4a1b3279fc0c7019a00da79ec6250aa606fe33487870f7a1f3a0dec1bd037e188279dc3e5073d3ce632084fe9e6f19742544f3589b60f22799c3d107f93cc603280729e5f04140954f2d89b60f32795c06501e201da794c0651e4f0ddc03b4f2587f23c8e399846f8f8a1d2a234c46f0c2211a2790c66b0cde149a281cc67096a31aa27fc50301a213fa78fc1d3039a00da78ec6171e37138c33b4f1989920e0c2dd8f17897219a43b68f158fae1f22789c25b04213c460e0820c8b3f16ec1c1859e9e1f188c328854d1e1b1ee43c2c7cd0f093c2e1128f098cd21c243d587d09e0f175c782c4db0ced3c0e2648383097d3c0626284ba9dff0424089817a9dfb1edc3eac7d70fa93bee2098415006d3be60e0825903e13bde26284e9081612e2327c6230c9d) (ReplayFast.packedGroup 6 0x1b5c07d8163019e054c35590a703f64242355c0cf20cd0786070818301a2033c02e86611f3a01ac1208247049e001485381e1213a157c2f88cee87c703840ec8183019e0f8c7ce8241048e32d484e8cb287c7076406781f320ce32d216bc66f03b205f40b180e1025a060c06880c300ba1984658808301f6420436486cd0d961f143d287b50d3a1aec36b815302aa0b5c66f839b0772337466d8369007e01b216bc0830306186430682b120760b5c1c280b683b3060c06880cf0186186430686611f02066c0ec905d21920f8c158909519c233148688fe319a640e410a8217006200d40af839f02c6337c04386ab05e2432c66a90c7213a1e9463c86af01291aae8689095034a41d437290930f4a323c3579037012a31e21f1d05d03363e048478c99113a0f8c355489d8cde18343358617010a331c674844f08e2148c288889c8d57326484790c920ba066c7c0818300ba1aac66380e1215a02dc35c8c8d0f6a000c7ee50ada11e331c337860d0cd6185c291847119d2144422782e716a9323682e908f198e038464c90c9030602f406780c300ba1ad435c87c50f6a1aa436f86cb025e42b407a82ed05e2057c672816304f2323410b80948d570394864905d03060174355800321891aae07290c920ba060c061805d0d56057c07a90c5825e1b343d286bb21ad1aae86d90c521b609240b18c99219241740c1805d016e1ad435c8c8d0f8a1ed435586df0d96086c09990dd1991436e0b18c990306017486d80e521ae3236864905d0306017435a86b90f8a1ed436f86cb025e04cc07b8c8d21bb13bc0d34c8d98ee40dc64650db82c619bc335809103021aac10b815d21b30a3c17d46ab81b2060c02e80950d561f1c35b90d7849202da64cd08f219241740cd8183017a033c061805d199e33b407080850492435c05b86b50d721f143da86a90dbe1b2c856812f05da0bc407a800301ee33dc0af8c9904f2058c81b8217012a321286bc19b07a6341a864d0c903360a4c0ec8ce1211e33b40a4906301a2033c06480c30cc207a401a8fb9073e343c86ac5971a1543260ec80cf018619848648fe3219b3ec46694fe383b240b482e90950292418c0c180d1019e01743308085049202dc35c87b50e6e433466f859719c617c42af8fe319b9434601d803d18f240dc64750cd83b240b482e80d101860174330839f19ba0c04186844f06ae0d9466d50c9a1920f8e1f18fb91eed432686487370f6a1ae4847818300ba434466380e1219a021c7dc80b721a7094467750d1a1921cdc3da86b903060174042824901ca02da867c2f104dd432686490cda11e0a4c0c180d1019e0324061805d0cc207a4018803502be0e7c0b18ccd19d603840428249016e1ad43e286df05ba0692864d08f052641740a49063019e032402e90c90b2e07bc2af8fe319d14326149905d019e032402e81ef0abe3f8c7dc8d08a1770d941ac50b18abe07aa857c51107fd41767c0819b19560764650905d1f73034406786610bbb15cc2f841d983363e040c180d1019e017433081d90bba327c65580e1049a42bc7dc90b1016e1ae43da86ed2116328c0d781e50abe17c482e4fe7819e030c3308f8303ba3f9c6514fb99f0217741268c9f01c2076430c860d03ae0ac402e866b05fa32940f982f110aa3ee22eed0bb0bba431607080eb1991177685d81d91f02186430681d705620524831819b03060344067805d218a07cc67b8cc9214e17743d286cd0dca431c86590aca18b07640c1824d1f393f6606780c30cc23e0c0ee8fe7198d3e7602e86cf0eee1bc40ee8011000a3e72367c05d0d4a1b3c7ec50c387c63dda85dd0bb019e431407281d91f02186430681d705620524831819b0306034402e90c30bba1e9486590cd20ce4322866c19b2172431c2fb8d0ea1970b6456750c98292418c068819b2186030c337866d0cc2165c33e90091a15431e37286cd0306030c02e812f026603d4274815f02c6069a85dc0e52175431607282ed217742ec0cd90c3a11633b42fb90c18cfa33ba85fc7a50e4142f68458cc6a17707640a490630336060c06880cf00ba17743d286cd0dca42b4667867d217317dc66850ad8306030c02e812f034a03d485641d9853207627d2c0b71f4a06aa804c39b20120e7a0eccf8100ba19ac64f80e1049a076417e904903e60bc47dc90b785ca216a7dccf81193e0bc40cd8cab215e060c05b83818d6a1f14386826e83b33e047dc8c730076066c65590af049a327c070818300ba033c85880b70d6e1f1c34886b50f8a1b7c34e86a90292418c05e80c300d607641c0815f02c6069404a90b585da42ce10b827887033e0464f80d10186198401980f5020e0e7c00b8c8919520e040b680969f733e040cd8cab215e093464f80e10306017406790b1016e1ad43e286df206e3ee483250b1810a0204651909d18e542be1ef8ca6a15b058c0af5049853232927dcc1631f02060c64f8fb92091177612381af010a198435d86ef016e07942af85dd0be23ddc68750ab81f6063404282c50532054c8408fcf0dad3ea600b80b71f521a42854c7770e01429e3308ce5214b02347d850a1a142330a845c1bb2115425e2889096a147019c0ce845f028142861628cee8e5f1ed4397509f8bee335239ec7250e7942760448661045e0842807d00f0bee338a7fccff9016d426e3e390998d6e)) (q (ReplayFast.packedGroup 6 0x3dde7eb86979f72067e0ec8183019e030c02e866f0cd619840cf8fe70d2e32c46628ce1205a020c0708f7705fa33541788fc5042e08446698523058a144458f4f778bee3dda34bc0cf0cc23ddc0cf80c300ba1a5c66780e120da17dc67b82f1215a06b40d7905ca0db1a5c7bb819f03e617dc67b505d842a33b234bcfe701a2033c3308f770be2157c0ec81830186017482e8697195e0384836909f042a00d40d6839f0d7a021c65e509f9f8232cc0d786bca0db0f7c65d4697a0ba3f9c06880cf0cc23ddc2f8855f03060174041869720da039435e83df199541b606780c30cc206b40d790a68d2f0384041905d1fce3ddc0c1805d0bee41b434b8381816e0bc41c0506d819e198406183df19e20bc485681ad035e0854674505d9eee17640f9906d01c20f5434bc1d91eee424404185d920da3f9c0c1805d0d2e4172848c5f7196941b685c8cc8a0bb3ddc2fb8cf10a2241261b483fea0430b145ab4fe7849a3ddc121909e9eef3ddc7c3c251049a338a7bbc0e5033e033c06186611f0e338c6688d0f1eee3f667d88cee9eef07646618083030601747bb80b70d6e1f1c37d86d501a202f40618661058a06bc10182171ef6054c0ab8013096a34341cd839f1a120e841868d0106ca3eb27c3c0e5033e076433e8ce119823e1c67682c51fb20f846834fd99f0e33b40d781d91982020c0c180d10186017433080b70d6e1ae43e387b50df61cdc10485971a160e7c6838301061a159485d8cfe9f0f033c0618ca58cc23ec2374c29b052a3c5235ecf8703bd067e0cf81d90c321834330819d0562327465086bd03e632948458ca3058a17dc65686e903b6176c56b46e9833e067465086bd03e632942fb81d9193a422c65182c50dd2323630a860d0cc215ec5b746e9833a067c65086bd03e632942fb8cad03b232748458ca30106093464f80e103060344061805d0cc2165c2ef8ca9016e0e7c35c8ca706021ed41b4906c8d7b067c0ce8ca1193e1ba41788ca51fb232340ec8c9d01060934070818300ba3f9c37887770d7a0f5c05b4fe7849a323e16e81dc8dd3067c0ce8ca1191a093406880cf00ba198437481df0abe17c46568565194d323606780c30cc206b40d7821519451ba602e819f033a076464e8ca1193e0384647824d0dd21f143868c8d04de4122646c19d033e327c07081d9193a020c650824d0306017437887770d7a02dc37687b50dfa1ac46468ca3035e0b1410485df1fb317dc6564c8d83b2067464e8083193e038406780c30cc2084484e8217191a31ca647c083049a060c06880cf018619847f386f10dda1ddc3da86bd0e3e02dc17582c51946085401a839f07a232a20cfc183019e01740cf8c8f20ba093414c9021217a431406c90911fb231dc376909d0f6a331c38f9030a18b060c14c824d204242f4041805d21223f6437887770d7a02dc85c83e11995424685e866b05fa424285ec1d9195d40860ec8caf03e60a64126818301a2033c02e86610106332407290bd035e0b14175871f0e421ed43d286ed2042079481d8cd0a15b090406880cf0cc217c42af81df1e8f3d1c13750a7842a331a84ac1270881424e3e687af0c154176647812d0c321834158905ca123020c14c824d030602f4067805d21021b343d286ef0dfe3f640f98cc9217a09e41f1c1af07c541d628583fea0bb0a64807c2d91201323e0cf8cc485af0b7486541e195be0b9458e419f8306403c0cf8fdf05ae038406780c300ba19ac330824d191e084482e80fb210241d4365816302ce1ed40f0871f05fa0bac162906518f541760ec8661019e030c1088fc10306017465a8cb3035e17dc66183d7016e400435c901b03c9323e0cf900f0cd60784357c27505f9067e807812d03b2067c16b818300ba32c407d90810d5e41d43658c7902c605943da8c8f0e3e40a41188cd3049240c616282eaa01f04b40ec819f053232c48078165191e0a3c66c500f83b232c40708183019e030c02e866120120b1486646af83b232c404182d701c2060c06780c300ba19840b381a520121b9416287a519a61abc108821700760252804c0fb01061b5c0a94fe39f7a01c236bc6d70daa1ed43e386cb0dc204c40d386ab888a142c27f42d785ba0bb407081d90306017416b81e11962020c84086c90d9a1f143d286a90d3a1aec35580b701c202f4061805d1fc601ac01c803b18f241940538cd5046240c27f1c1d91962020c17680e1017a033c1308cd520ca09e463c8217191b00ec7f146ab85e2403c66a41e183b2060c06880c30cde19b433081e11fbe1aac65a9063211617dc661900920691aae0c18fdf01c2017404190810d9a1e9435d86ef191a1aaa7efc0e103e609047ce4c8d80ba060c84086cd0f4a1b243e286a903c232347ef503b8abe17c27efc0e1017a033c02e8279042e40ec7ef824f0bee326281dc083019e030c33081ad000a085463d8fe382ce02527efc08303061bbc06880cf0cc207942af85f1204232668458cee991b01740c190810d9a1e9437f8083017a033c0d7824704f20f8e10b907e83c303840c180cf00ba0f8c04190810d921b343e287a50d3a1aec37781e103e6419c355c18301a2033c33090a7035e091c05b81e51fbe157c2f88cf885af0bb40ec866f02fa0b5c1f180830cde07640be805d03060f8c84086c90f8a1a7436687a50dde07840f986cb0f6a) (ReplayFast.packedGroup 6 0x864041805d0cc2094c84e8211042a321410b81ad0076312c04a837f029a005a10cc1d904321ba40c880830cfa33fa7ecc30d01de0f3267fc0e50492430c02e80b70d6a1ae43e287b50e961cdc68490c319fd3eb6873839e99ff01741b4808f0cc213d4276835707f20c041d0839c8dd3086404786610dd2034c11e839b073e0e841808cff211e3eb46744cff8dd2034c11e8cff04a603940ec86610432023c1cf830d21860644041805d016e1ad43e2869d0cfa3c8e02e8ce31a1233e468081f3007e0d940374cff83b24302374c1d9043219f43744c4b80760262374c08f0cc23f621c0c445028908660ec84b50cfa34320ecc6610702086404783e707360e7c68383a106020c3467f803f06ca020c02e80e507a612cc11e825704ba33dc67081f3031e0762259c3d301ca19842f8855f07f63c8c85242198702342c25784b7189642b4041805d01ca0f44259823d04ae097412d8cf719c233b40f981af031e02dc35b86b90f8e1ed437d86ed1efe08247c1821d0432166437444b3870212cc7fb8ced21ca06146674f4783e63d1a872c38121ca342a86dc3d100ba0c1c86d50e58cc217c42af83d101ca020c02e8249016e1adc35c87c70f6a1b5437d8737070e341c852c05d21b53fde33090a489670e042598d0a9e8f3d1c7c144b38702341c1b480c1018e0f4407290ad010601740c78ca519da092405b86b50d6e1f143e3874b0df60fec1d0838307460e9c1038cff190a085c7fb44ad84323c521c0c38104ba095c11e80d3018a12b425984b5032242b4041866121ca43b41cd839f07420c0418690f683b3076405b50f78322020c02e80e507aa3eb405b8cfb0d6a0dbc87ac7c50e960fea876c05d189233d466f80e507aa06bc0f980b70d7a1ad435b86b90f8a1f1c3da870d0df61bb4135820903ba16f410c85330dd143961c0825b019643921c0c1370cde19b43308381011e0f9c1cd839f0be200d40148021061a03541e6809d21d715f40ea4381a1d609241c084b5032242b4041805d0cc21b5c07d80e507aa02dc35a86b70d721f143e387b50e961b5437d873702a643d41ea80e5018e03340608d0306d242c48768202a1d712d433090e321d6023c1f38029073d43ce641823b1f73086c7dc438180ce06448568083026e0174337866d0cc243ac12490f3011e0f9c1cd839f01aa17c41d08301061a035c1e680ef0ae63eb466e8ccb19e20f540f98380a1e712d40c8808300ba198407283d5016e1ad435c87c50f6a1d2c39b90f321eb17c42af8d0307aa039402e836907fe13a41ad50f3810612d4072819100ba0f5405b86b90f6a1cdc35b87c70df61b5435a87c50e96019c09b80c70182340c1b490b1040643b40a980f5002643c61ab90ef888a0502858c05d035a00540d783592162337a876c1630cde19b410b90ed014e02b402983c2a1db0f54641809309da0fe27bcc1630182031c0b28167192e3de464150eb896a438c87490e5a1ca33a2856d0ad21d5439e01480d4a15b12d433082c521ce009c01180290196033410a90aca1d719841628fb119d9439e25a82c521ce33a468190e9811a198412d8215006a0f9c1cf50e7858a439625a81370cde19b433090e3011e0f9c1cd839f074200d4180830d079a43947d6c08301ca0da47d650e58cc208f412180d5042a03bc67250e38cc233ac7d8c08d04b63ec20ecc6b9202a01ba0cfcd0f089e32b209bc0e503b204dc0cf8cbaa1c30b140ac50d7800e01b286ac67d21a9432e6688f7b058a085c0ac801104051afe35f80b6a10b19f46854f7789960b142cb84b5096e0e1c10382090716312c33c82d321951b5e65584b519511a5e33e8d06833f1a5c7bb819d026e07640cf908f1f82060c02e8ccb194e421407d86d6a10b329c67480fb210943261eb8d089eef04dc7bb81631996059c8328c80a1770f546834697826e1a5c804cd070cfa342209bc3d30d2e07640cf908f1f82060c02e90bd016e04dc804506da0da33ba804c3d30d2e067c0ec80d1019e0324061866121920e7c85d830d197104de0ec819f211e3f041e9818300ba1a5c85e80b70d721ed436586b50f8a1b7c09b90d719de402466350d7826e07640cf908f1f820f4c0c1805d0d2e42f405b86b70f8e1bec36a82c521ae054a86fc4370951435e00980110406085c1b490d6826f07640cf908f1f820f4c0c1805d0d2e42f405b86b90f6a1cdc09b8f76a1bb0174098413782c6067c0ec80cf0192030c02e86190c1a06e483281eb03d2322c2af8055051e0aac09b80370602436e1b48358a013402483650d783b2067c8478fc107a6060c02e8697217a02dc35d87a50e421ae43da87371eee02f406780c906b2434e2af90d183de09e414982ed05d542d602e80b70d761e9439086b90f6a1cdc35b87c70df60d9418183590abe07ac0f781ad0526080c85a82eaa19b007c0f550cb836e06d42e18f14a193067c84781d9218f418c81a8cc2a18b165c1c7500983b2067c8478cb3030601740ce8ca32102402416a81a4a17b092486950bb8d721ed439b8301006a01741b290b106b142e614981e8a15b0e7c675446f8a2211ba853d0150e9d427e1698f14870f09241628013002a05641c382088d2b017434a506d8cfa33b282ec44f20193f763da8fdca05b3f0c68483d91a191c4635087b50e22433a7f3c6b5016d3ee617882c514d1))) (q (q (ReplayFast.packedGroup 6 0x6dc1f281e319b63c8c2eec66107ae17746844f23811e19840a683e5073e0c3467d81370a0a142c1cd83a119ba43242fb8cf103e600fc02e836f00de1a843da874f0801336e1e981e298830dac1b28cfc83c7053409b81b707ca1414285808f0cc20e7c186830107360e840f18249031e020c02e80b70d6a1ae43e287b50e961cdc10c8cfb187b0dbc1fc486d811e19841cf830d00520e6c336825501aa03bc79641b7836e0f4c68181e3036e0b141c2904c90d30bc45924797a02e06aa0dbc1e30492063c041805d016e1adc3e386d50df61d040db8797036a340a3cbc1b7029a164468488670f2e340a433c6610bb91e5e0a681370b22141428581e30492020c0c7805d016e1adc3e386fb0d6a1f143a582c519ba06bc10483831e651aae02e855f0d7a07cc67841d9831e020c0ec459187d234220dbc1e30492020c0c7805d016e1ae43da87370d6e1f1c3a086fb0daa0b140a684e7026e1aac0da8c49036e1424222836906ae158e37d86d50106004c00a830902a6082410184cb05a6164478b41b783c60924041818f00ba02dc35b87c70daa1bec3a086ab036a158c03485d90d721ed439b82c501a60da48588203042e3f5c06080d300d2020c0c7805d016e1aec3d287210d721ed439b86b70f8e1b540db90d3214906de041801302a63de466641b5858a09240c780830cc212dc25783870b2e0e2c104886d040e0e842e18011036e06d410b867902a6058c16980931e2a30f402880ae8ac71aac2ec81e30492020c0c7805d016e1ae43da86ed0e6e1adc3e387410df61b5416281370c2a18342bd856319be40140d786bd03ca219c434820303e60b7410b8cf516463d5466690a51ef2004c0a945638bb2183430a857b058a09240c780830cc212dc25783870b2e0e2c1048b6f040e170c00881af036e06d42b181531882427a355c14d0cc21aac3cb8d0d07d217723cbc1e30492020c0c7805d016e1ae43da87370d6e1f1c37d86d5029a04dc1c390c11e451aae66d81e30492020c0c7805d016e1ae43da86ed0d6e1f1c37d82c5029a139c3558cdf19ea06bc0f9820904063f942de85330b36159c3cb87cd1e4b1f6433f4cdb83c60924041818f00ba02dc35a87c50e96053409b8cdb04aa3c8c68683e90a0a142c8244f2380d2078c1248083031e017405b86b90f6a1cdc35b87c70df61b5435a87c50e960b140a681370cc20e1c1b490db04320d5c2af83a107060e9c22290cd10da081c284821701820fa40558c8699b71aac2fb8d0c8d57078c1248083031e017405b86b90f6a1cdc35b87c70df61b5435a87c50e960b140a68387026e01741b4821906ae0e0c22282090a1206bc1f48ce2843301741b483570d560fe20f1c18f029a020c0f18219070243a41e990c887030f4c6744219826e0f942848445011e19841cf830d060200a401a805d0432417c87482151f0e094c05b86b50d721f143da869d0e6e3c8c66d838119b9336e02e835706ba0d942b28cda843304dc1f285050a16023c330839f061a0c041cd83a119d2339c10c83651e4933e63a583f883c733e47e18cf904a2063c0a6808300ba02dc35a86b90f8a1ed43a5873703c6423c675907519d1086609b805d043141d6183805d06d23fde1ab844520ea13fa0f1ccf9029a3fac84581e3031e020c66e825100ba02dc7fb80cb0703023435c87b50dda1ad43e2870d04a204dc02e866119e207cc1c08217042600c40d681dd05260a6409f8ca68703094413541e3811a0944041818f00ba02dc35c87b50dda1cdc09b866121ce337c8028cf503e6077c0f181ad002a0a4c14c821506ba32a40658380a1cf020c02e80b70d721ed439b8137060e3fdc860c0d30433142422282189fd70944041818f00ba02dc35c87b50e6e33ac6698ce90aca436a67cc14d0d2a34341e88cef011a417c6718f87031e020c02e80b70d6a1ae43e287b50d3a1cdc64c8cf903e634241838369011a04dc02e866106ae01bc222803b0a12321c0698fea8d2b19841f486950bbb09742ee46958bee42b48608694a1cb07cc861c2991f3943061e983d11a0542b6121824d19a91a562fb83e9031e020c02e8661016e1ae43da87370dda1a54674909da13a096c81d509d80ba198466e8ce919e2023412d821503e606b40ef4695826e0fa4284844500ba438c183821986d20d5a0ecc0fb053240320a6c1d90432053434a8f7781ca020c0c782c51fae42746878d0707c2092c02e80b70d6a1f1435c87b50e6e1bb47bb80690d6e1f1c37d874b04aa42b4852855f03d606b42ed8208a15b023c3308301073a0e841fd4f779a1e092c68383e1026e017430a860d19c215ec0d7856503ca219c1ad8293053211140a28caa8d2b076410c8d0f029a341c1f0808f010633b482f8ce1049e1594072818f011e417c670909d1a0e3ddc34a81f319ed42761b48d069eef023c1298ca4829b03940a64cff99c2343c30a860d0cc2341c2bd8c4b8aca2dba374c2532139053610c8d0b03b2086468783dd010601740c78251016e1adc3e386d50df61d040a6908f19da165c1628f7706ff08240088152829b076410c8d0f07ba020c0c7805d04a202dc35b87c70df633840a68ced0b2e0b140d78208829b086467081d91a1e0f74041818f00ba094405b814d19ee07cc04682510cc23dfc10b81bb0425053604686b70f8e1a4435a87c50d52) (ReplayFast.packedGroup 6 0x31c02e83811a1a337c2ee8c47195132960698661018e04dc0b08031042a42f4019836901ca0f3c080805d0a9e0fac1ce83a120da02141d24c47810a06bc14c8fc6988b33bc2b28cd290db04046619063211640d41f2903e8f5f04048204791849a334a355c08b1f46058401281070d560352256c10107d2153c1f383cf018e04dc2568cbd1a16337c7c08161195203d414c905c8d5703bc0c0469986ae1a567d7869c8ad3040409b8661197615a467445dd820204dc3308cbd19d615a67f08160895b040483183830959153e0c9819719563e0466044ad810e0da402e83a5816e43d435a438180ba021c34c90da8203039408042d785e22c7216ac2d703c1087602e8f4683b31114284414da026338a080c1d902020f3c1e985dd19e20f5c1e983d11a12053466e8d0303e643a4810838082030764335866d0bfa0b540a6808300ba1984436821d211e219c12183e907ce063c6238d031a0e33a405b82c50d6e2d743e385930b3219ec36a86fb0e820e1c0ac83890022040c08083a5095a080a10ec18f05aa21b42ec81d9029a020c02e8661048602dc35a86b70f8a1f1c34e86d50df632941628b5d0d2a05641b7801102060404101821d0d562d6c29986330ad21e3c3c887d70f9a1e0c3d7854f0c162d642ae8c448d571aac66e4ca583b2020c02e82d510da090c05b86b90f6a1bb46528ce90cc24272652c14d0106017433080c701a6063c66e824d03e602dc35a86b90f8a1ed438686ed1efe09bc10b82d704220a4c7c18ce890db076467842d583b219ac33685fd10da219c0c783690106017416a8249016e1ad435b87c50f8e1a7436a82c50d2b0534041805d02b2000c03642d583b242b434a886d06d2020c02e8661016e0b54874825b207642c216ac08300ba02dc35c87b50dda1adc3e386d50d6a1f14386869d029a334c0f9806f000600140ac81dd05aa09ba34ac1d919ca43a434a8d0119ed21b60ec866b0cda17f40c783e707d2329406080d3019a031c1b4814d010601744368249016e1ad435b90b10f8a1f1c2af874b0daa43341ff83fb07423ddc68583a7058a32140ab816301513dde1b490c090db0f9c1f48ca5211e0da40ec808300ba33b4672824310d932960ec866b0cda17f40c783e901a6031c0ec814d1eee338467b81f3194a33b4810c2c514813dde1f38d0186d20764041805d215a21b605b86b50f8a1d2c86083fe83b304dc0ec8d01079e0f4c1e890bb0a0a21b46814d01831e34040ec8f772042219c847814d026e198468385051a1221b467482c516ba41d62cb8d029eef34040ec908f010601741b490210bee42f405b86b90f6a1cdc35b87c70e821b540ec908f029a020c09b805d1eee1424282844510da0d5c83a801321c13dde0a680831a1e33b47bb90b51a1540862fb84e70cfa4082173c4e705ce11ba862d073035542d618390c49a03076484785f71a0205343308d090cfa33a41628b5d0b2e341c1f28d029a03063c0ec908f0bee42f4041805d016e1aec3d287210d721ed439b86b70f8e1bec36a8d0101820954034814d216a0b140ac801300224294101855f042e434285ad08f19da0f9483ac6b90f6a1cdc35a87c50e96423c83a8cea9a0317dc041805d016e1adc3e386d509ce0fac1b480c1018e076412a8069029a198486482c5216a2cb40ab81590cfa34040b180f501f20c3464d839d00ae0cd409550c98cfa3262173c66f0cd6144429182e6a18313bc86042e785ce2d5a858c6b90f6a1cdc35b87c70daa42c48525009800a01aa7f5c2471f050f8e13a821084331f1c3a041d983b20f4c1eb85f71a11076680482190bee3e1c0ec438d811a094c06a41d9826e142422285f70106063c02e80b70d721ed439b838d0d6e1f1c3a086fb0daa1ad43e2874b0a0a142c3308cdd1a120764653845f1a0a0dc41fc83a107c6340c67dc08f07350f8e0a6808321ce0e9c8628c810dd233a21c6c05d06d2432210cc18f20120534041805d07d20f947c380b70d6a1adc35c87c50f8e1ed43a587410e6e0e3466e8cdf19c60c1c8718218871b020c0c7805d016e1adc3e387410df61ad43e286a907ca034c063814d0cc23fac1b485911a060f8c1c683890b2e001c67d4feb8106063c02e80b70d6e1f1c3a086fb0daa18341f486150af60f94066814d1fd6340c1f190e707113fae041818f00ba02dc35c87b50e6e1adc3e386d5029a04dc7f582c502b22d6c07a801301f615941ab90ef19593fae64c908b1fd5402686985f720111af602e80b70d6a1f1434e806f000a1af267dcce90dd20844640821701310f8e12680c1018e020c1d083a3074e33ec64086e900a633a41f180aaa1cf063c0418387211633a2869c5f71f0e0f4c041805d031e434c05b50e3a18a0e9c86bccd30dd231e2869c5f70d721ed439b86b50f8a1d2c34e902106d20f4c86990a50aca33848578cc4a04319ac3378523029a343c6688c990a224082869c05d21ad43261ab835b06020c1c82490051a19413602e904ca183017435b86b90f8e1ed436a873706ae42c60c7814d0106004c1838159058a438a84fc0b71f9604c282fc0b70d6a1ae43e287b50d3a1cdc826c06d000e0d5a824c6611f87023c1cf4f798cde19b404883a707921984791cb430bb62d0266dc29903c7165c56b414d81ca05320dbc06904aa03520dac6d50df61d040da414d829a)) (q (ReplayFast.packedGroup 6 0x2dc35b87c70daa1bec86581568d330b1430686150af63fa41e786610d32165c0da8b6f0f8e1adc05b80e9198a15946654699879e03040338ce319a206bc07480b70d6e1f1c36a86fb0406082410b83831ef6054c00180f91ff6326c643804f20211a5e0748691a13606d22b4c2c50cfa2d5c2888cd0896302c430a860d0cc231646338c6d058a165c2bd8c4b18c512b60748ccc873f02c40748c56833f3f042fb80b118b633ac67783dd19a601840338161073e067c05b439f8162316c67783dd19a6018407880670d721ed439b8ce9060e31141ac835d06be111403a801d02810e6e06d8f8f18f501f6026807c833f037c63d8047202105861248790829b0d7c03d413782321e94363410187d2219a05ac05d016e017435c87b50d9642e409740b1833e040409b805d0cc212b4047814d00d2423c2c884b102c202c405a854f07ca1424824839b0d561114180830d07423e0422f8cbb18820d5c34c873282c319840478101026e15a46848cbb02c200cc1cf83e50d2d15a6330808f026e01742b4869102c20394019839f073a0f3c1f283a10d7a02dc0428ca3113a33b235ec6b50d331f143a5836907f51a46080813700ba32d464e8fc11986038c1f080b70d721ed439b869120920c041868cb906ca0d5c222844f0a1233022b4c101026e01747c08cb51f82330c07183e1016e1ae43da87370d2241240198301061a32e41b290f089630f9c433414d895a067c080813700ba053405880b50a9e0f9428490490d561114180830d1f02117c65c8cb5197632c4620803f03e61a64037414d833e42b4080814d19e232ec66e80e31f0212c20a6c19f095a42b42b48661011e04dc35e8161006605341cf46bda15a15a4080805d198632d4658900107c2038c0f9869120920c3465c83650d7a1a3c00681de8d230f943d74569820204dc02e83e721d24124019830d1ee232e465a8cbb19623f0401f836501c607cc037869d0f8a1ad41e980b68967311c65644ad895a067c7eb44ad895a219c0cf84b3192e3e0407290ad19e2337435584b1a1ca329a255c4b109563c52259c4ad10ce12b42598f810d56067c07286190c1a42b4158856904b61a4467a8cdf21ca32a2355c1930312327a348c30707b2021c856808b026e058407a8f8100ba02dc35a86b70d721f143e387b50d3a1a4436586ed0d561bc4650900b02611bc6045813702c2041c07a8f8100ba06bc00b803d192632240f982991f051aae045813702c2041c6728c91200e334a2b4c6610be21604652438187b20e02259c4ad020232f4433830707b2067c0808cb501c604dc30c860d0cd632c40f984b30a1214142b48cbf08be124464e82b105fa32bc14c836905e22b6a2b4c1370a12111402e836b06ae1ccc3e2869d00e112ce0808cb103e612cc12d8cb3035e0f64043824301c601742a780b70d6a1ae43e287b50e1a1bb4647826e89670c1c08090630cc217c42c0836909660e0c52544ad833e040409b805d0cc2031c06680d3079e0fa4072854f0ad23e040b0803101ea041c10a8591095a33c46818ca7192a021c05b86b50d721f143da869d0d96401c09790b919b912b60cf80d3018e04dc2b481610062033425685dd8ae607aa2c8c24904863392256c19f215a04041f4854f01ca034c33080c7026e15a40b08031042a3e0407a85dd010a186430682b10cd612b417e82d48ad304041f4854f01ca0f3c02e8cb5197a330465d8243010e0da405b86b50f8a1d2c8578cae833f17dc09b866f0cda19842b4819f211e09543558591011e0e6c1cf8fd9036d067e2b48101026e19840cf86f1011e0e7c65d803302c11bc60cf85f71f0e15a40809063026e325c35582531a1241d47c08ceb1946064c045813702c203d47c0810120c6017404383dd0b2e334c6518299025e1b343d286bb016e0384663419f8bee3e1c2b48101026e0174330819f0a121114436808f07360e7c1d0803500660c041868f711972330c6589001007e0d941f0835d0e661cd439d87c50f8e1ddc39586910de20ca4193906f0202418c2dc852d187e01747e08cb3035e407400b829b052a10247c9486d8ad204dc0cf85090a0a17dc30c860d0c2e21b47c082b108da1244652c369120b2414172891690db422c2c8419f8bee15a408081370cc2067c047839f00663dc4820419f8bee3e1c2b4810120c604dc81687af0d56094c836808521aa022c09b816101ea3e04080854f195a067c671829901ca4032355c66f0d55164608090c68ad30f3c06680c70bee040409b805d01ca21b42b4854f0b22423c85e8c971f02058401880f519d2329c04280b720b61ae41498fdc8b23040443685690a9e17dc7c38ca48ad3034c063810120c616441f290750ad1329607283cf01a6031c09b805d0cc2325c7c08161006203d410a8ce919ba329c04282991f9117761e780d3018e01742ee8cd31946021c14c80b71f96406264bc101197521b606980cd018e17dc0809063026e19844368f8102c200c40838215217a05340f5855f194a0f94655836901ca0f3c06980c700ba0e042ee8c97010a00f47be4ca58bee3294436414d81a61984063813702c200c410a80f51f0204048318ca507ca0534655c193195a32a4623c5971945053685e80e5079e0404831805d188e311404280b70d721ed4365814d00ba15946568299025d311e07283cf01a6) (q (ReplayFast.packedGroup 6 0x3a4668439b81e2423c034839b198d1af603d908f1f821af42fb86c7031e42f436b82c50e66198481680b700c621ac2cb8d088e6703c412a80690d6e1aec3e387a50df61c843748279042e41fc378c1ad03d6012c2b446e9858a03c40c7825500d20bb413a903121a20a4c2b4801f20b51b5e84790bd19de0f7467480f100c60c1c05b86b50d721f143da874b0e6e3fdc847806906be0d8403b804d19cd1b1e0c7908f217a02c43308c6d18b60f742cb82c516ba21ac0da87c70d6e0e7c05b46bd8bee12cc255414d829a07aa34bd01f0411078e335866f0a46018c6748d0719960b14288886280f7078c65e807b215a32d433582fd195e3f5c65883d1010e039c0c48061016e1aec3d287210d6a1f1438682f10cc2433c7e282170d2e32cc0468f128d2f02c462a8065196e080410d82eb18ea076c076869716451aae12d85f08d330194025807687d702c416141e38cd601ec0f1903287c702c43308c6d18b6315c2cb82c510d1078e3308fb103c5080e337866b199233dc25a85230a222e6c16c8b5683c701ec10181e30162319c33080d1019e17c405e80c90cd60bf466686970cf1078e330820301a2033c2f880bd019201ec30c860d0cd60bf41f5819d0562078c1f182c50d2e02c462c8c5d18ae314c1788299158d1a5e023856883c71864306820307d606740f145698b0201da101c07b040615a2348c0eb07aa02da2b4cceb058a02c46338cf50cde19ac17e8ccd05e219e407680470a420fa428285090a4e01942b44521963a02c463380650cde19ac68584f509da2c6c58f85690a4119e66758cf50cda43ca281c6bb016d0fae335807b05fa0b0433d82d78cde19b411d817d05ae0b141f58503096a333c7dc8c848a072c7453782f1043631da1f5ccc918fe33dc0b384b513ad0b5e6728c7b198e33b40b382f1096a27a2160c0b118b6317462b8503058a0b5a101c20319a60b1403d8cd505820194337866b05fa0fac66280ed008e0bc458e84b50cf2338203ac35f00e919ee02380652021080e03d82c100ca42b4337866b05fa0fac0768047040619e61f485050a12149c2b4c49100e9080e0768061031e020c2b182c5035e165435b87c70daa1bec10182171fea15a40b1815702a603ec36b459587a202dc07580e9199115a602380ed01120194337860d0cda185c7fa80ab02f63fcc1e1810506ea3eda2b1c66b0cde148c6728cc719da0bc425a851117350fae335807b05fa19bc30c860d0cda0f240be83eb07d21414284852708be078e15881e287d719b411d866f0cd6148c2b182c507d612d44eb8b3b16ae2c745378093034631da2b1c66b0cde148c6728c7b198e33b41d382f10a222e02160d0ad031e020c0588c5918b6317403080eb07a202dc35d87a50e420b0225bc16302a50b06162818f016219bc3358c5705820bc41f485050a1240c4293829908be314a03dc07b096e422c86344b784be4242259c04b1e9512c60238f4a895f018485543e3817a03240588f8f18b5078e337866d079205f425782c503c612c414c8cc507c631e2258cc9f07c631ca257ccc719a631ec65183a702ce0a644e043eb990a333c1f1c167074e274a160c66b0cde148c058850318d6315c2888b5683c7198456b8acf07062b2a03dc60d00f617dc30a857b019e030c30c866103c6337c686900505820ac4654829915aa0b1416c8ceb07c62b92160c19d2109078e03d85f71f0e183430a857b205a3fa404181830c3219841f582b1095e024437484b303c60b0486b8cc5058a165c074869116b90b0614c84b1058a328a0f1c66105820b140f144b38c1a18542bd902d010602c4337866d0cc231b46718cad1a123344850829901f603a456b8acf15aa40341c1835515962b241bb83c2895f183430a857b0cde19b41e4817d095e12cc63c8cc5074e3de40b382e5138112ce336866f0792158c25b84b2895f338c6568c8719320a641d382c515950fae03d85f7019e030c330819d09560fac257906c80f7422c03d44af895e08522b1c29918e60b947bc44b38cc212cc58544b78cc2159464083a70bb62bda259cb1507062bd2257c0f102c112ae0588c6d058719f46354161804e053600f807281333fe404c407b80f617dc0c790c680f718342fb86150af60b0c8638619029a0ac4162807b19be32a4686900505322b5203dc2c30bee431c16286190c1a053415881611f820fac25584af01e2019430686170a0a1424236849100f512c63308299194e32b42598c4a895f0b1433084af16ba2b3c2cb84b119c512be16284ab205a3fa425784b119c61a5c66244b18532329c65684b30aca3232257c0c1019a19bc336866115ae0e0c56583c90786011c79344ab8162198462c8c5319b631b2161c5f7218e1864306814d056233ac6698ca305320b066778c430c2a18343308ce90af6311456a8b0b162a0b0c15e84b7095e19e42ca858f1e29067e33d82bb058212aa0a6c19f0bee431c0a6866f0cd6158c686867d0962342a2b1c66f0cd60fac258c5050a12117c29343eb858a0fac2cb867d19fd0fae337866b1a1e12d42918568829b067c2fb84b1079e030403381611f82185430683eb09ce3fa42bd86991892337c68184ad1a1a0b142b280b716b61adc35c87c70f6a158c39b814d06b11a662fb8fc1033e12c40b08fe9079e030433082c50d322d742cb8cd101d2) (ReplayFast.packedGroup 6 0x16460718165210e401a137c7ab0e1102de0398203016e09bc6a78e5d096e385c1478e70896f07cc07182430e22401a137c1af00c202141218067031e0b1410486fb0f8e1adc3878353096e041409f819d0b22038c0f9826f05e21a4474b426f848609ba2c8c19d031e090c3488d9886a7090c04281af058a082437e87b50dda1a84349806101f20e140b28d5f01c607cc01e8fe5002e01bc1a98e94896f090c04281af058a082437d87c70e1e34c471080e303e6433a05bc0850486019c6b68e631cfe038c0c782c505e21af47138105027e02f40ce8eb7016e1f1c36a86fb0412164400884b6816f017435b86e1016e13cc0d546bd82ca1aee1bf81a48b33038c80345938d163c12039c20300ce01cc7368ea31d76020c0c782c5049a06bc10487010eee1b6c2cc8df50b263a240b3838501f21aec7164593810603d4082815302d638b2039c2030486164c03985990096019c03c81050d77413c09f40799bd63a140738e6701060184714804100f20ddc7628ec307a60ebc7fd407380c2090c04281af0b3201cc6e88e5d01ba086c0c482050df61f1c35b80b707a639e235cc0dd0436059c33c45dd8bba086c6fb4073848606bc35c8067027e02f402580728d7303d408283850d6b1ad40b381651b691ad66ef816b1c4119e604282c504121c043bb86b1070a000c04a4269848609a22eec6fb0f8e1c3c1218e8d04d3039c1788268870b02140c782c5070a054a2c9c2431d3e398c042818f058a39fc07385991bc6086c0b382070e021ddc35886db0b250dfe04286e50dc21e943e386ff0daa0dfa2ccc04700ce40422cacfd50df5158e83482068407080c2b18e6d1d463aec7258083058a09340d782090ad31bf43da86cb0735158e33d85630ad2399c7238deb01ba3a141788167031e0e6c83981a48ad3090c04281af0ad238ec6e0818f058a037410d82090e021ddc35886db1c7e059c2c9c0950006054a2b4c1af010a090c2b48dd11cba037410d82f1040a1bec3e3870f04d915a614c8193035e021412182c501f6082437d87010f8e1ddc38e86db2062054c1788ddf1d1a05ac1478e208ac7090c74f8e631c8a378c042818f058a03ec10d82070e021ddc36d83e302a50e6e0c78061053242021c3c74b07f9080e1c38ea31d3e35b47318e45010a0b140c780fb0736080c2b481530ac639fa2c8c0850112081c10b8ffe8ad3063c07186d50f8e1b8473f82f1034a158e0b28521851e389a1cdc18f01c6017416280850486420436486cd0d961f143d287b50d3a0e6c37f871f040e098c818439b80ba021436787770e0240241044387849a0e1c14c8e3b1c963514723808303e6038c16281af04121bec3e3870f219e38fa1c3c24d070e353c7368e3b01c607cc0c98f9c870f09340308083031e0e1c16281af04121bf437d87b50f8e1b2c376871d1f0640c41cd90811c9512b61478e2c870f063c12683871d750f8e0b38e7e873707cc1788d5e870f391c6bb81f301c63e721c2c2d704110b9e2e5823a85af41c436c42c18eee1c8a101cea9053239320cfc4ef15650576392874680f71f14369407580ea01ec10182c280f701d405882c100f6057484785910cd60bf403a8203010e3e040588c5d01d6314c62b805f03260bc40cf8c5101ee0b5c0cd8c6b07b602dc35a86b90f8a1ed436f86cb035604bc098829309d20b5216bc0b11f02314c02f80871f46058c0d286e30dca1ed43d286cb0d7604c405b8445079e0f6c2848c6a833f02c462d8c5d187619b481b8107189a08ec7b8821b20862a0c0cd8a690b2616640cf8c6a82bb01d4058815d0583080c633415d80ea3e0430c860d056219ac03d82fd02ba080e16b82c100ca19bc0399011017a080a16bc107209e3dc20aec2d520a20e1404390ad1f02078c0588c5918ba03ac6298299032602dc35c87b50d96409407b812e80f701ec03480751f021864306815d05563dd20aec07b00d201d40ae905120b6007c0188f71017a01cc03d908f0162319c62d85f70b2e31b20aec07b02ba03c403a82c11f99057603d80750162319c2fb8c6d0162423c62d859707ba09247c08c5300be315c0c4808704aa0e7c05b86b70f8e1bec3a082b302ba085c102801507160e9c8338c4c858702c462f42c18092022c3379054840706047d1407b80ea3e0430c860d056201ec0788065011619bc0398f8f003a012482941e380be0184650407ba0a2022c058866118ce17dc636859718b6094c10a80311ee2066c161407580f6423c03a90c704ba02c48138c54836b06e4080c25d016701a42ee40758cd602cc17e807b211e01a4058866100ea319c67a8ccd19d619e417882c5008e03b45928521020234342ed8569164505360dc81d480eb02cc7eb807b04ba02cc33582fd029a063c84785911f8201a443380c107d20b5c2b181e30406011c2ca86b70d721f1c3da86d50df61cdc1c38075037207aa03ad08f03c6063c034855f00ea0f441ac8d07199612d407582e6829b423c0588c5d058204041f140b381660e6c0588c6701e201ec2fb8d0d211e33ac0c790bd04aa3f0425683d7016e05340da439b80c6340a0dac0f104aa1adc35d87c70f4a1bec390907f0dd242ca0a6c0b118ce01a437840b38bee01ec8478fc10d8e1af41cd82c5016603c484790bd04aa01a433086d70b2e2d740da87c70f42179c2af814c8daf))))) (q (q (q (ReplayFast.packedGroup 6 0x1a74103806c87c7398c13483e31bc509a644e8e9f1cc61be47318e9f113a3aa429080f9002209a244ec06b10db058c832486b8b62249a434c4df0ced1be6001800507090046162824900f61be443180110411218e162818f02a51f5e259806a8fa712c403547d1891a10447b747cf8a2a0fe235dc1850d751f3618183568f97179c39286f28f9301cc1a547c78a6e16ca3e2c5c50b651ef62aa86208f6b0ebc04b47b386ee3dca3d7c4df08791eb632e82b88f5714540d34239847219da3d4c03506911e863bc86bf0d3a1cf43d047a7837a07523d2c65d09491e86037800706ad1c7620f811a8e1f3e640d3470d888a140216bc15305ae0822378cf9b0dd91bbe0258f308d830f4c74a43878ef20e1a2eec5c90ced12b60df854a861f15741a542698d82046210dc76d09d612e2103c3691d6501e61f781a680e70c44187862080d701cc149820700c201ac03c8e6d1d7633cc6fa8249058a063c04181af04121bf437f8ffd2152406c7dd90bf0d62079417586331d12059c06d82ef02ae0e1433c909909ee000c11085e30cfe025c3ec84c90e2503760248f3080f301ac10380dd1d7a3a141788e6700f235dc37884ac80f30904032804b051e01e206ec207048201ac0d782691ffa1c3c06e8e5d1ba20bc406d821b04d903761038073052606bc120806b04d21bfc85f80dd0bba3a3206ec6ef01ba086c33c828f0d691bbe6ef85dd85e21bea134c20504d2086c6e844b78d7a0502256c28f1c5109a6162820880d7081c03584ad1cd901ae33d820700e612dc7338d77031e3a1417886f11c520a4c3c48e4705e2038c0f982410dde077400285dd00d6058c35287a10e2a085c13446ef85261e2472382f101c607cc3778fb50dca1c340d2826902c6085c3d044b7840e19ec03981af04820a4c25b81f31abe353c17882c50df608247fe871c896f06bc12082930dda1bac3778ffd0dca082410282c5042e353c72e80e3096e0bc43c481891c2e38ec84487a1820a40a41468141051e1af632482a8855f03e41c242a7854e184c157420780e60a4c7318e9f1d460b1412486bd1bc6086c10386ff217e1bec1788e7e8d7b398c74f8249058a3a8c33d8d6d01c639fc17886bd1c4e0a3c75440b580d202d235ec1850d7919e612486788133020404c421d84820872347c0630d1d0e1612483848f3f021483f479b81ca30f23cac3d5215d1e4e273889c8f23018c80e46c381f21b0a3c7c18721b91e260c38fde8f0f0f4c852406f80ba01ba035c05d00d501b602e806c80e3017403845518c4a15420a9c08302a5077603081dc840b02141024155810605520acc08302b10d660318358812b020404a438b810e0e2a1abc06306ad0d76031835c86b7018c1ad41578106055a0f2c06103c9077e03081de826b017c09a413180be04c2099c05f026504be02f812e8713021c1c440978102025a212c627084910a63138428884f189c21344238c4e108a104c08504110e3e043838e8ca3188c32846558c461952210c6270841081e04282068aa718942a9454b8c4a152a2a6c6250a991e060338fd28ec71ef43b146f58f7a1bd23bfc7bd0f0d1c4e3e687128e0b1f3438247698f6a1da2362c7b50d891de63e28fe6802f1f1400b473f8f8a1e7a394c7c50e7d1c9e39487268e171ca438547778f021dfa3bac7810ee91d963c087648ebf1e043af476b8f561e6a3aac7ab0f251d263d587488e8f1eac3c4468d8fae1a323a0c7d70f291cde3eb878e8e4b1c943d447338e4a1de2398c7250ea91cb639287308e471ddc3d347218f4a1daa372c7a50dc91c7e3e3872c8cd31f4c33447138f9619a2388c7c90cd11c263e886688e031f3c334460b8f66182a346c7ad0c15005e34680168bbb038402e85dc8df70b140c7824905d51bc602e818501c607cc01e81650bb91bb60308fea8407061410146e980d2416a0e2c64103890e5e0478396815f022405740ab811202aa0f4c06903d10e660478398873b023c1ce45af8cc216ba0f8c06903e107b603481ec83d701a40f541ef80d207ba10ac08d04290836046820c841f02341074211811a0842370c08d1e21084e04682128b6719842d9413f80ce04fa0a2c0670289051e03381468153022405440a78112029a056c0890159050e03381428283019c0a045b18cc216c22dac6610b6916b633085ac80ef019403b415b8116056a0afc08b02bd1b661be80748a9f063c2a746d780963caa36ac0691df11b4e0588c6c8d9f02c463546cd816231a2365c0b118cd1b260588c628d8f02c463046b98162317235bc0b118b51a860588c588d2302c462b45958162314a2c8c0b118a1158e0588c4c86a702c462a40b78dc60692039c073016e1a4412183531cc6353c6e88e671cba07cc040821b035e08142ca826886a7063c2b183531aee3a1417885911c520a3c75e45dda10e01aa1a9c08304860b140d7835304121bec3e3870f0d4207cc2ee828f1c4236d410d82688d43090c6af86b91a3d158e04182431d3e35b473f8de3058a038c0b3803b0436158a05bc0b70d2339b475184ad9d76020c0c782c5049a06bc10487010eee1b6c7658e89095a080e04180f902ca054a05bc073040602dc7338e9f1aee063c0f98e8505e216443488e288d27150401b4691820a019c09f819d1d8e0bc407186910a2206aa348c0e304861b943d28713219d) (ReplayFast.packedGroup 6 0x5f2011c0c5018e030c011808b102a2c2c40648158596022404585c31132312c2708815104205e26bbc7010f761952410c1171041312e44c85c305960224045817f022e049c40a88219042188c24186690e021d7c62548998112022c26184d3099e05fc09388989123023c04685bd0b8222426b6c3830971353e20384229a8b00ac00d812a9a3f0e0c2d04d0f851e05fa686c56d0c41342e2e8823a912b0224046808b1b92395c0b68e109123225411088909a1313b425d469b8d36108a683c6410cbd321e64384209a07188c6214d0184b207040f54cff99ee06e48754cf784aa33a267ac053015533ce301860708a533c60e381c90c4133be042823f208933a60dc81ea99cf0f74183856506b933962b2835a99c7021c1ed877899c303bc11780aa99bf136c1db867699bb0dbc76b4cdb84a608b466ac1bb0419334e786865099a3137424584111eb9333e02c87c8999b0e9c1d18db09497292c1ab4ccba08e12ea664c5b50b920e5a663c03b074e025a662c4b50711054e0c680fb02a533063bb86688e3b011438e4cbf8b9216ba65cc0f701f6369265bc1111ee132d602f909e995f016401b4cad8a7a191c3104cab830e3f440994ca9891612441a34237846e03bc05544f789ee177c33f4ca789c602940c04ca58faa19fa650c9d505a22c6264fc52b0a99327620284750845326e34286769933136433b4c9789b210ea64ac27505fd324e083815a9923183433b4c758b7e31d2647c5c50ced32362e88676869f412433b4345868a00841a74c898d0219da643c75f0cd132163418676990313b463fc4c50a2d31e63dc904a98ef1d643c2854b0c0e108263ac3230765130627a84c098e7173433b4c6d8bb219fa635c33f088131a6324847098cf19241554c65882210fa631c68b0a393186343852698bf1c243b585a098bb104421e4c5b8d0e19da62cc5370b59315e34582fa987f13b425e477d987e1df262ac7c10c9d314e194871f0e9931463dc864e989b1a2433b4c4b8f76108c302864e98930494220417189a205c2623c48308420c641e64c3b898e30ea622c4c30ced310e82b864e82e3020c04082d1034605c2620d07d0ee230fe3dd864e987b1a2c33b4c3b880e12fa585c4e31e9e0354044817c95eb014c0544adb99f63f0c1868f2c95970d6434a806e959314ec2d642eb84860bc482282c105d52b1e26e8180956700fc1b2835914971a54036489d9c121594700486d808e02a2435c1990216056a292c5d70795147e29286730a3d218e088815a8faf03c43e9c04d1e511f1e0cc813e8dff064c14c812e8dfb075414182908df3012c1bc80768d27150c34946bb87aa0f4c77845458a8a188235ac4e10ced1a5e39e8356896302141248faa840f021412482c50d2d01ae26d83c28023004403587d701ca35da035c01101ca004403582071a9e12c406f8dd086ff104421d4207802201ac103837f207a347c06d8d5e86ff004403584b101d2357a157c2f50ced081e10381af002201ac1bf86b509620abc71080db1b691ad61578d3086ff1ad42588d3102ca357a081c407097100460088ebd002201ac1478e6719d60dfc6f58e2902d605e4081437f81de0dfa358c3d7213109c634482fa80f30f543bc4011802201ac03c8e71051e39746e88e1702f205b4081c5f70bf216c4465407981de09c473840118022081c035807901de040a354c03b06de0ebc0368679a106025a081c18f020501e60c780788ad30dc4036839b8d4e1cc41ff407980d6081c00880790207091c0d782c504121bf437f90a9202a3eec37286b10ad2040c431800300da0a3c6fb839b1d19040e14781031bed15a635a8863000603e40368db51c420e6e04b83f1034d0dfe8328051046a055e05584e30b9e0e1203cc247035e021403082c504121bf437f8ffd202a3f3c7dd86e5217e42641cd837f10da218c0ab80f5000603e40368079009e15a4176823520ce02ac12b85cf10d515a616286bb0df613dc1498e97095f067409f407980f238821c2c5fb0ced0dfe832816310c638fc00181a707de01b216bc5c90b6509c6832823500a202ac2719022844317143e3421f803a3cc210dcfbf1f4d040e0b38e8c8023081c12381af010a0184035810301e203bc6a78d5f1a3e063c162816706fe0b5c1048011034e000c7fe86a921320fb404b410380d6040c2598d4e8207081c12381af010a01840358271031e12bc2598c651abe0b141c2867900220dfc10480030206087c11086a9034e1bfc7fe8097099e3eec84c87110436055a275c4c50e0112be0488247035e059c35a8d5f058a082437e8fcf07361e0471f43e384ae09e2138c207048e06bc042806100d609c40c783e31a3e357c16284af01120dfc1048d45034e1bfc7fe80671f7642640ab83cf09d636640ce80d51b26095c1f08d9a87c7081c0d787d307c514861eb83a487c70e1425780f91b821e046da427180d6081c12381af010a0184138818f07c6347c162808904121bf47fe8fcf21320e6c1e78d4500ce03540ce83d51b310f8e12381af096215a2138c20700d6095c1388d1f058a148411b886a84e3095c12381af00c20f8c0b18271205515a635a82c50f0208242b48dc08a43058c81580a71abe013c0b28d3087c7021470482c5031e0f5c34b426984963fc2103c7d71ada09a46f180d900763a7c73183e30022)) (q (ReplayFast.packedGroup 6 0xa3c07e482386d23a4a3f1c43706960d1c2e98c6a8acf0da41478edc8ac3193c65287b681fb03f422ecd71103903f607e80651a5e0dc41b78f7f08ba38d4717865d106a1584408881b2096131c3dc87590851158644c833f1032208c317864f0f721edc3c2876119e6154222ecf7f08b30d7c14ec029003209ee2ae834881fb0da407e41b1819a032428440ff8afa3b2a07ec06501fa03fc32c84931ca503fe07e80651a6a35c41b3844500ca16441af8d3308b2117407f88990a32146c6d040ff86be22ac7bf83d3036209ec07f855f052f15742c540ff8fca03fc454427b80ca03a469241b180ce019469081871a4903fe03281b300d2349c0338d21189e164402d8297053a34dc13d8d0c81fb35c403280691a4e019c6908d2b019a016c69281871cb634cc7bf83d306c203a432e80fd06aa113422880ff036606c404080871a223acc69841b380ca01a4693824f048234dc2fb8d288363061c28190450dca3e440d840ff80ca34cc695865d00d2349c62781b301fe1e0c3db855d0aa2193c45741b1830e079414982b905da06aa07fc1b303621a3207ec06500d2349c0338d21189e016c3f188a3049a0a647f8900d1fda004c07e80ff06ba159c2b08eb4853b3fc47f6835d00260c2c184900d053a3ad214bc565049e3fc47f6835d00260c2c184900d053a0a5c75ac64f0d1a1eda72dc44b1031394e1b38d329b433dfc7bc86769b331ce47f68f411fe2002c0984d718a160fd26a8c52d0b7215326a4c61b0c1e11b2635c02500323c6c09548298bf20e12392c24d21850c3e0148019061d144e2898e5b02d63772289c16d02ca373a1fac3f51a920dc41af8659019a032425385071ee90fd66a483f506de0dc439283f106be196441a88090caa1ee43db87850faa144c41187e10952157477447e18822137c63545138fc220a428985d9105f18ac33f47e18a561542289c0690c8a15ec294853b0a9616e441743f59a920dbc1b8872507de0fd432c88350caa1ee43e087590eee144c28b84cd09a2204409387e68a271f7408b844500d2019c02d8513085220443f084371ca23ac414c824d19551f86222806900ce394c75a8f4f0c921f826a4c72500ca3ca46cb4ce78bae02941e6472587ea0fbc1b383691eee17d41af8659019a0324034806700ca016c01485051b3a35c46a48da1049e15947c28d510106063435f873d0e4a179c2c68fc31b32339c22284a69f0b00940648f709eef0d841b480cd019201947bb85051b1d3dee27090949ac703340148d629eef0d7c7bd8f770cb212a27bbc3671eed3dee1b38f851ef63dda3f0c05b053209343f08caa9f0b033406480650a0a1b3a7bdc35f1e263e12691cd4b1a4a34440b38d229a973dec68b816b1a953dee0b681651a293c4e01480190b9e15641a44d638b9e17141cc46599ac619747c7835f1ef6123c32c857f1d95196632e8065058619646c18f7d1e263e1621986769ef70d7c032802900323dec7c28d829ef70d7c032802900320da41b08f7b1b013e4e7be8d829f1f16244034acb802a00145654f878b82154a7c2c36906de16141a58ed49e2720741f88f129eff3dfc7c1c36906de38c27bfc0651a5b34bc1b08d2c9efb0da41b78ed49ef716141a54f79805200642ac834a9e230da476e4ec58baa19da6b1cf291d8a3de46b180691e223ae27bccd631eef3ca47bac0651b3a0da47794f47880a10826b1cf471ac60dc47628f119e22201a762c643056a3b126b1c065103a14547948d629e8f3ddc7a385891ee93dde0348e810a2a2072559c30315653dd640e8f5d100e3d3c24088109ebb2074403847b10313d3e033841108d93d1e06680c90c82141a795c71f064d3c462c187ed1e221fda09ac1e51f3e04d2794c0cd01921412793c5c707313c56652877a9e27173c4044f1183b620a277cc4e109c60d1a778c22d04f13b2e414880706aa2062763c1f30fd93b16034806705020ab2761cf31003e07a2347c6a30e720da482641df8d1e077a75ec30306c60d5a3e5c0470f953aee0268f849d6f030405f85f09d670ee4751c30d072d3a7e1c585e70e461d1274bc4b502b13a5620b8e8d862a188244ac24703c91f2e076807684cb018c2b280870b2e06bc13287cb03bd09961328703840a1c0c39285e684cb099444a85e69d131dac3b94e8582820ac273fc06903d600b406a4e6d8f721e142a547b1899609f40a787b09ccf1044731c6490c4138fe2df8e3e9cbb01247b94e4d88260d22725c3211c8f14b42a54e4589ba148a71fc31f0a9538ee1908c769c5b19d40be817b009e02aa714c64908cd389e26284ed097138862eb80a50475386e2e082cf04c608aa70bc053015d38462ed856a9c131d8422a4e0189b61a2c2ee4df58bf20be26ecc4951a0d370630f82909983330428b4b0b8c5e2c2a448c75f0841182e3af860a90a3008c13847f58b862242011c0230fe9213e047808d0b7e16ec427822110a11fd668587f49b37125c21d4d0b8112023413a8d0a8047008c3ff4c4b8112022c270812702fd310e322846c961711e4621489989b2122c62e48958e464112406c01b03a9008e15b88390046085c047801b011a00b4406820103aa0884418480d851e20343f54821811e02241e448158a5a1532406c08d112a20340b3816b1c35203644a8089011a36ac0b28dd880470224045802309ba) (ReplayFast.packedGroup 6 0x113c22884d90882193c308861b0f6e15ec3ea8c6c853b211423980fd012a045c44c88110caa1ee43ac8361103607de2638407084106c60d8865881ff0d7c42280950052006414e83f5103a07dc1a48ca901fd07de42285990cba0e8407e829d07ea03a40c3809507a603dc1af81f7067e1294222813119e61b420fbc0fd053a21142cc865d106a0e841af83f5103a03a40c3809507a60da42398117005200641a586ff08a2193c3df86f70fba016c3f681f918d607da14ec09507a60da41af884501fa166408b806900ca0064013834f076e354c3488d170cba0efc41484a70952355c120829d07420ee41e087e11abe0c1c0ea858b0cee08c42af85f51aaa35942cb8e9e876f0d3c04a835f0052006413d806506d2345c1e0835f084a01943488c5a869f21143f1834f08661164048835f1e260f221a7c8450b321f8c219835f019a00a4824834f076e0d7c03480670cee196c25386890f5a192414082b0876f03340148019076e3c9c1a4434f908a1f8c014843306be006445583490ab21a1c01480cd069d22ae01480cd20921a1c66f4845812a0da404a8367012a0f4c03280fd1ac201a46b782990fba061c07b805b108a03a47e4484580d201946b78241049e35fc2fb8d9e8e1f184430f82b08dff226440c45998b32019404a83d301fa019c69f80f700d2359c6ac87dd01d21c3c7e786fe8e1f01940338d3f030e01a46b3805b049a3fc21dfc02900320efc455459986d20252187cee71dc2165c76041b1889e20620abc195089e04c204ac1b101fa1664745870f1d0e025411a80650d9202ec00c8157014d025601e8ddd01b2211418786ad012a085c0338e3d00d239f406580bb04f20acc14c87f6861f21140338e3d01ee00f41af86c50236106c187836f1d252116064802502c6056c289470f836216640348ec71cf91666422870f031206c407e80e1007a0d7c034806706de0fd40d386e3202a1b1462a85991c86313c7584c5580ce3b3c7248c4f861e03dc20d811a8e1f0fd40d8836f189e211407e80e1007a0d7c62a80f7030e1c3a1fac50b07e9315603286c900ce00a400c8e511df220a2627c7e7108b00940b180c901fa06c41b7815b108922ae2198346908b05940b180e100ca1b2405d806900ce016c00c85131cc238e473b80a9030e0efc1dc83c11cf20e1404383d11cd616641208fbc901318bc229876518a90fbe1fa88448363019407e81b11aba0fbc285806500ce350c0c380f702623f3c37180c9004a03a40d3816311550fbe03280671a8603f40d88d5d030e03dc0988fcf0dc603a41fa81a702c605b41f78d1c87eb14441fa43ef80ca0fbc4048d7487df03a403280671a86061c07b81311f9e1b8c0348d6b019200940428247196a0fbc0d388ab82b605946a647a582da1e92404c0bb003208c405347a581b6025a132c649056106c603280671a8611141328d95089206c46cb44258052006426c88aa84cb019413284451b06109426c868700ca1b241af86770b9e20247898d631b120e8c6c9442586be1e92132c35f088a01947ae8d95094e196440e84e9103506ce1b08d8081fb06cc1328c4f01fa10940328ca59ab60d846ae4c6b84820e1a627c1b301fa313c27383fc989f009400c84d909ba04ac7bf48a380ce01941b08d408e6735ac1b08d6884cb0dbc13245679e3a138c22044f985321e22204c64508e109961b481b304ca03f41af84f91daa19741ea8e3100ce39442738409088a129421a83fc89f3208c212c5111039102640c819508e6142c249848b106a204432a87b90eb210942048407026213e439986d087fb1a1c29141b386be00a400c827b1146099407e84e706be019c0d984370cba12941fe86170c1a11c21fec35f114609942b381b3989e0da407e83a107be31ac03281b300ce34840ca80cd00b6349407483fd0e96338c3bc8d3101023acc6884c6b989e01941b480fd0a223492627c0fd189e31ac2888e1e98d701946978ca500ce38340ca83d501ca0d7c02d8029003231ac35f87310aba0d241d083fc99e71cc41fe4ca580d23894120824f1c5617dc71b4c6b819a02040438db31d6638ca627c0650d92228c132835f0052006421b83470acf159c34390df0cb6159a451c26500ca1f8c21b8d2b06d238ba3f1c35f061d1b6630f861308e11176317864e84cb0994147845d06d20dc471a445d80ca394c697426591460da41b88eda81fb1b641b480fd08ba099436c868706e202c41af836f189e3ba236cc26508ba03f41af80650db21f8c6528d9506da31ac6c44ca580ca1b643f1835f06ce0d846c68c6b8d0e313e6278f130ced313e0148019087222ae26d8346914701946c183671b091f8e06680c900ce185c306846d0a111b660328d9d06ce365a2b3c437115509962b3845d01fa0d7c03280290032228c13286cf06c2363c21b83470db21a1c635426581fa11742b388a306be146428d836104ca01a4032802900321a843f18d6891571b646354265819a00a400c8265115610dc1a38c6b115f412403a48ab80ca1b1c33b426587a6019c03286d91a82356c0c388ab1ae6091c2f98d630bf236446c582651af522ae06580270ba2171410746d9886e3de2365c0cd00ca00a482486d90d95228e2b388a301f922a62638d4e914701941478d828acf117407e85670a3602c41af80290032228c3f18f7c9147))) (q (q (ReplayFast.packedGroup 6 0x131c5cd4807930e2534240896880b7016c4034bbd977e2f245de8bc2979b13346994bbf977e2fec5e64c05898a30125dfcbf9181a11fc5df4bfb88f212145e34bcd979a11dc61144f99c9e3aac6c28ecd09f23a3a5e1cbfb08f62f0a77cc47d090e250a773c94708fe25b2770c0c10a013b7667d8d539aa611c276cc4cf098a254a76ac253041d3b2e08d8f97034d3b1e79f80c30a093b0602f8fda9bf73b8476c83a91bf53ad62778b949d3f17346444e9789ea20ba5cbc4f5172d3a4e208848f08753a36277847d0ac13a260a484be9d0f13342628c029cf313442678a089cef0c341ce4c4f8822313a736c04f014d39ae26884c5144928c651885c1137135562768d54989f123c6274e618c8e14fc3104e5b89ea13b46114a2f9cb630ac2658a2e9cb713142688a269c7b186c3088e3c9ca7137c05083410799392e7258b8109922e6a725c4c5099e2dfa724c4c51339390e4f484c513d538f60f3857a983f13d460f48ab91562b0271cc6231aed38de32286209c6b16e42de89b49b2716e46c94be997d2133c2688a049c6738cc5c084d713d538ce26784d113c92fa65f484d71451349e2e88d269c6316f47184cd38b72334c7234e3195823e346d04cbb8b821c4a448c32119761e2e448878a9abb35743274e2b898e134c5f14e2597de33ea706c4c7099a30a26eec059069536862ed86330cfd367e1918c769b37131c26984cd17c1364e2de8a869b23024c6fd4d8b89b61472214c4290f15360e26987089a7b14ac3168f0e8ecb1d943af8635080a13bc69e4c878c4e321a6c0c62d0ca135fe2ec85fc9aeb01440574d7386263a325e7c57f0b122f3a552c5b915492fbe06980c11ae52b0629985db0b352aa656085c10b7e2aa2560cac10b862fba552c5bd0b762a926b9c2791ad135c678482289adf01440544bdd942a135c5ee4d6b9e1a1952214c75f085135a61f385fc81fb16fc07e4d6589de33026b1c5b90e2535860df854c9abf11fc4a44d5d8f721dbc77b4d5b834626026acc6450af5355e0d188ca8efb1df428b4d5589de3062624c4df06823122437c05b10dd354e068813e9a9b00c4019821501a63f0a6a5c0cf01a2352a623c483188e195262fc3371939033601480cd1f85311e27187b90eb2311a627c64108cd18063af878a8bff0f9c12d8d4a8b43313c2ff86010b423a2425f4c4f8e22317c3b68c4e8133010404c4d4b842a34a601a8fc28fb734a43ed4c6d9dee3d6463648ab8c5622ac3cc4d4789da13bc5fb4bbd88fa121c5de4d3f880e389a69ac4071c4e18ac69a4d3d88420d842294d3b8832188269cc4a908cd308627a8c2098d3106409d8c689a6f33746c2477b8eda1dea69acf570ca134ce24184288b4714cc2ed85a29a6313bc28b4d2f80b20f32695c339079934a63dd904a9a4f09d42ac4d258e2631e2655c05f195534862968d178c563c3a664c6251991344e0e08259042933ce0ed90789793120424184751791339e24084751285339623e895e99bf176c5b14cc98b7214b462f4cc389de15821eec3dd1d3d12c60c784b0840f063c10347e181ca1f82347c0e50d1d32f607081a6870303941c0421d81c6087222bc62f08ad06460c88e96997716e47254cb387c233923dac0df0f69130620584c0987f131461f46a981be1aa23cfc2490f3d1e5607487948f2704b43c9479184961e42658c4d91b35196e02c865a87130f441c44ca983361142650c19b02b51e9602087a4993b138c6734c958d123252636c4cd19391f1e08587c69597020c0438cbd19760214659908f196243a466186150c1a2b2a635c15f006619847d180d11f8601d262cc5c718b131560cd8458877f15bc1df484f8b86213a370c2590dc1305626284cf111908ce2d283bd04663054055801f0042083c069839883bf15940ef4c4f8c0e12fa60ac0bf0182083c01a8398959715942bd882a91571eec32848a3837207a244ac4990cbd21b6246843a908b170464f41ef84aa07ba41ad05f0002003c525481d837207b240dccc90b5d077e56581de903306bc44a481199420b2416689e68fdb131c3f6445788f2101422b47ed89aa134c50147e789b210f23f2c961099622fa3f1cc1506462fd23f0c3710a2a0ffa3eec0ed10d91bfe0248f2e8cb708b42ae8659837607522ccc53f006d158631585608ab31a242fe4389860a0e8c1c4445982263dc2228c3e50a0910962e48541072a16b21fac4dd0d0e32321f7c105053e04fa1dfc60f0c2a186c0e1834f84aa07aa14ec0f10df103fe2df854a81fb18b42958e6d0ca102562df8f0e80b7025407f805b06d2019c03283671a8d016e033806501fe025402d83691a71016e04a8369069e03fc04a80fd022e0d7c03380650052006402d8d1302da0efc14e834707de10cc0c043bf81fa03fc033806500b6344c0b6834f022e0fbc1dbc4e30301016e03280ff00ce01a469d834f0b2a02541af829d077e0f4c1fa88291a7a090422c83a10fca03a402d8189070d0d3e07f809506be0a74789809501fe0a74033806506be10942ca8c5a853b0da445140ff812a0da407f41b189be110207fc0ff108a166404a80fd06be0a740d88f37022e032405d8065004a0064208844109c2137c3f3815b0152352a0d8c1b1094d0a764228599053a197441a429d81fe2114239809501fa045c1af80690c9a0a7440c8ecb094a) (ReplayFast.packedGroup 6 0x2ef423984e70a0a0674236864915aa201a29cc539006a0e5477382d696332b345de841716e600d40e880210b9a14e4019857d0156308c05f80bd018203bc1068f710a0a2c6475b85fd0ce605ec1478f7f100e0b3c31190190b7a349258ccbbd08e616bc2ec8e2916312b362e687cb03a200cc2ae80350afa34e46fe84e320de084c1e1837d07220c4c74a84f91766409456684a91c623ad45428ba9174e16f44554e31a0961ee43b785611b3a3bcc7778ec915ca0d941628c3f16e92ece546902d176638c45d84acda04a12a47148acd05ca2b8227cc5051952033c0ce817b03d60a3c25484f89d2b138c1e1902b1d2a3dc40cc9069093e3c0c836506f8bf619dc25486cca0db3a641788ed0a0d312a4234502b99523a560bd828f09523a3a6fec035004200cc3e580ab017e02f406080ef1d6e07ac7b88cfb0bfa19cc0bd828f095237f269cc5cd0aba34e42718395078534e601a81d10042173429c80ab017e02f4060820d0a0a16bc11085d91a722e5e74a902b1d6a2e5c5cd4e959d2a419e16c90309d2b3c0c2b04d3986260df474a8b89205640941728d3915c32b7c2768ae09d2b19848338e950c922c62833c28116332c6477ec62b20963bf45bb4ed39dc619f47724e9b9d360bc476950638ce6417e6b48cfaa0b73c7c81f905aa0bb191c81a86209a8f2c646a3505b823a0a4282ac03d00d9414e2e1822a9df3061c65a4ad785b22342566cad515ad078656681e09dcf1734109904318b12d9e77c8ee689032dcc16c905309022d9a594c4871651414e5c982d916a541365a482d91715411e3248d3a9eff12a480e8f7ea08716cc2f6820ca083047401b503f85060a1401b5035850e40d281ec5f5207701d433b4f7f9dca3dfc16c846194ea176c53b445b88c2116c3104f7f9efe2a2a80ed01d100d34e63248d38a06b0a2401b503384ba07aa7c6c9410906251a76dc5bb115539ce03a83849a8f2c9c1728ae8983b13bc60e4bf99a8e2fe26fecedf1d563b6c6c28ee51ce6093c2b2818f07012b9e5738b7315ae2e22573cad505ba2bba572cba90bb62e9a177d04b0ac21f0416c87771e46337c26782ef0a2d2b5e2b08ae505ca2b5a572cae70bb62b9256bcb250bb62c8a56ad04b0f6e0b6416e87d515ae368456a4cdf99be2d92177c62b05b20bbc6818f2307e216ec5994cc38c921064144862098b7102c27a863896ef2ddc33f4b3589c23bec01b811f08792cae26e8c5a8903120459a4af98ac22cac57c8dfd198613b459e42658a0a13fc0ce826496ef0b7416c8ad109da2b3a595cb2d09ea2caa5b9cb7316f22e4c2408baa96e72dcc242848316ed2b36566865483c32b7432a87b90eb207dc0f04e8f9d9a0bc47474bfd925a0fc44954bf997f213d45fe4f039f1a25dc27a896c99cf339c781483580c620d258cc2dd05b22b6256ecadd05ca2c62818cb4516ce0fc459a502d974613b45d54af9968e13d45a44aef95f22bbc1f88b10a0571f6c5c4cb8917552b3616e87b905b21d6456681f7159d332e26e8c848c6f18ac31b4b1b963a332c58d452589c61492813cf8f072d2e265c483f116f1081e0d78206986f295c0ed8c36a04b2c7c58e8d3516311f6e3ed882e99872f846618bde987b172c33084dd1879408e4b0847912d540863158cd2a03f259c23c89729ca339444b44adb95b63cd21e4c3c915b72b6c1c88f3aa03b23cc24288eea033259c242894aa02712144af4e51929a11dc4ba4d419a820da472844af88da12bc2334f6f89ba0cd47b78413202219c41e18f3b0a3d404626e85269deb0e0c77a500b92fe13244ae459b8a5a166a804c5890571401e3158814a00b1374800c49118c13ffe26e8f849e4b13244a74b059e4a1c4231bc6350c6e2c127fdc2b705f5332e31a84f50816332c33f4ff9818214227fbc3211f0d3fd618f8f869fe7131c6124feb89c210f27f3c47d12dd3f9624189649dbb3d5c76e45998c8a188429ec53d0b313f862e7833507853f7e73080369fbb01641a48fdb806a07527ecc60909753f5639886e69fa7393c83e4fd18a5a16e47874fcd81d20e926b5cd6b0a99382670487b69f9711047e3c3190aa520562dc8814988311f46204fc188fa25aa7dec48d18b93ee62e783cc9f6f105c29e8e369f5b13b44bf4faba0d60fe234dc69b0ca920563278f0d10293e9e23c896c9f3f0a3c0c04f9d811e3eb27cdc48f18b93e661918f769f1f138c7c2454b8632152a78acf150a2d067e276819e9f1b13b4277896a9d6b13b475a4f858b9e32227bfc5db15113de6296859c9eef06fc7234f7584521c2c3c64aa9899a13145ff460183b615aa280c3e50a01109e21386011c8d2a965528aa89ebb0c8c0fb86010aa53bb608b8473084537f618e8eed074e37f2781cf0312813c4e7898946988318bc6204f59882e3c7a18bc417062d3d5e1f28cfa9e9f105c3104f3786fa0c641e14f299f2a1cd2793c2b51ed13c963b684ba9e2711dc4b64f0388f6257a76ac7131e49393e0a4817a9b3706ec76a4c239b36308a57bcaf70b8616ec5334af795ee16f452e4ab1863a07da54eca9d0b8616ec5584a9d97b616f454e4d33880e3c0a684cb75063a2dfa611cc23099e13145e94c2397aa13245fe4bfb880e342255fcabf0b7616f45514abf97da170c55f4bc9890612144a34bc3899a131c6154b73971a121c5b94bbf899a)) (q (ReplayFast.packedGroup 6 0x198451e42ef83c211845b98c230c4640745e482cf1a4a170c4a742258bda0bbc2fe4201840208920f0c5cd03c21a1c230809b11563cb479a833117de412478d48ab915617340f086870052118451ece250b9a1a1c81d48ab83c217343308b2a83c30784437c029024e026c0c047658666104c22047638bd216ba27cc5c30b7a2e1a1d4c6451a7508a6045803683c31734014809b03c215741e584f9153a40f42548229051e397476f8ed71d7e37e47728d850752165c66e8bb88453026c014818083c300a404d85cd0eca026c01484f9073a00cc0f085cd095208a467d80d107ca1d8a27cc57d09f11dc60478a9289f300a42e6809b09f21d962ae83cc89f314dc2e680290cc219dc2fa85af18b2078404d81cd041a02fc06780d30d3212a41cb84f900661d8e7698f711a1d192e16c8a6e890328f42698a3e83c300a4230809b0b9a07841c284811ce509e605c80c504f112062e685fb0cee412467d833107990e16069876285df094c12b85ae83c300a433085cd0709016e0268f728053118426e84e1090200a426e84e3115500a62e684dd09c60bbc014855d0aaa118432a87b70faa418c27084c30cde026c315877103c22ddc16c82810952016c747828f02f22be4045821c83c3158432a87b90ede1d64437864b022e05e4045814903c20a0410e8b1b1d6a1d920f0c56115ba2b840f082e51a122fec58f47718ce635fa014c2ef08c2137427184e10cde19cc2e685370ee234e41cb83130bfa17640148bbd16e62b5477e88068053176427183970052023c1be84dd09c629e48338b8894f3137432a87b70faa1ee43b784e309c2130c337862b14f215845bb8281043a3c0a53cc623204a29e41658d250b862e045bf8d3f16f512065b9848114e30b64538464b8c961d9458f464b89da41346848bcc87c706640a042ef89c6137427084c308c22ac417783e31ed2047458c857d19ed0f8e32584a90afa2abc1f18ee50cfa2b9a177c461156213842718aaf09ba130c337809b05160a3c0bc8f7100660e742be83e30aaa0ae482384a9177a22ac7818a7f05de2ff2558c0cf1f411d9655f876487c73adc1f14763818209e2230c09b0d12118426e876288c3026c230868909c21d8a3dac0430f69118604d84610d121d8a54ec1bb04251d8e86c81808c9740744038bc90ec6192a455c987129a0fc44ae47718b9a17ac6b48c5888c3074427184c30d121184403901d1792192c17e87638596188c12f8aaf20322a741008f0a8c971dc45a544618d120bec27184c3056612a4325868905fa2abc2be85f708c22afc3b2876316c62d941be88aa955f336c2e685370bee16ba365c6cb02fa060404584bf020e015c03a8a93861a00da53fcabf0eca1d8a538c771165e12145a5477189062ca23b2c6230caa35dc3dc875905962abc5518a9315622ada3b1cb3d16ae337c77a8b6488c319543dc876f0c461d8c1728af71aee0b2c23047638caa1edc3ea876309da1f6c79183f116663684598476396760fc4596446188c20b9415e8a5f14c229746998a668c9740c41728aee8c7303dc098409b8b9a022404d86890c9618e459586cb1c8a3c8425284fd09f63d5417e464b8b9a138409386770c2e1574220463981361f2c0e681d100a21a242e686390cee198410986b709521b34403901d2032080432582c28d772484241891a8c971a242e68677051e15742c886c7083e246a31cc68909c602ac07782fc8c130f6c35d4539873e0e92283c6890d5d11862308a6f09da1f6a25fc03500623dc406888ae893f0c4c1cb409b8b9a157404d84e1024e1104221861708222cac25342298bea417c81e421d95aa411c7ac40cd9b0a3b340f98eaa813715743e585cd01362cac066828f058503363638591008a13742858163073e05ec7c086c90b2a0f4c1b080f707fe04647ca874c819702f47fc409b83a2032c0e6821d0a7215742be85cd0aaa026c2718051011202441e1837d1f86033479d80d307ce3cfc81f8279023a17f4148866b093e12fc5d9822914f2412c81287b904021dbc5d08ba91a7e2e4225fc11d0522127c06982791599127e5de841915aa0ae210ec051019614e40e8857d0f9602242e6839d015602ec05f80bd018203bc75b82110a0a17f403a86730aaa33a478f903f023a3bfc148817b0c42042c28384bf20d2127c3258b9705262b9475a821c8a0f11cc2348bbc897f01d428382b8819714e40e8857d011202442e686610a6e014469c837d1b3a138c1c981cd1e3617d440d81fb041a032c0678f1f0a0a29c45b98229205a2de45d18bab164e2ec45c984071a7e0b943b88ae90ec631a431c8b988453047482590250f721f0438287190ede29e416582290cc6393c16582e5058e182425f8adf17362dd45c58c690eca2e5253cca7f150a34d45414a71823a02440bd814914e20b645af8a7916a6291c1678c3b04c61dcc137822294e3024482587b90e0a0b6453882cf0446098c4684a7194e229bc69a8a6c959b12a45664d9d815603041cb4d398a6e173462c85b30376410a58cc281096d2b561408e628a0f0a0425486210c92141c566d06d0cfa3a6a10ecd9d1d923b4410e8eb8896f12dc153453983a217342ae857d159a11cc5de8b73082e2c64271853907860e4469c8e2916e6024480e8807059e412c80c8ad51dfa1ee42de8705045214341008cde9a73) (q (ReplayFast.packedGroup 6 0x142c75d86991b6202f406083610e1a2d92714c3d10e963aec6d88ccd06c20fe2677c23d047e09041228dab1b5238a46dd47a386c236c4026835f1ee5051e0a38da28e7f01940db838d1b5239cc6d547238b5217c2278c3b71b5206e4075873f0e961e8c7f6872307c2018c1b483ff09e2157c6808dab19de064c6d181ed16670a846d744f186d20f843c390db06b63e346da84f1171236e2381c24b0e051d4e1298ef0876f093c2b283e101d6077c6888f491b6e369c7fc83670e9e1d4c7f6872306b20d6c2f38301060e3e34223858d1b6a36e41f283b70731077e075824f03e60da40ef43b7830e06146d18da5076e2cca5c4c3d320c61e8c39f8fed0e960d645c48303074238c46d85063848a03ac1e985e70b1a418c1ac8fed0e9e0ffc2858ca920cf063c6d2506386023cea7c6c3071b6a0c0c6d8800f048a03ac1e980630d7e0e9439883a11f1a38c46dc505b9a0236aa7c6c7951b4d1f1e6d381850f8e3692739cdb30fae36c40788085049e01842b283e10606369c34c835f1ce60d62716c67d1b7134362b2830307c20d722b8c5711a1936362e78e2c97930d841b48d8c900f201c7c68bc9090e258a827cf69209b0154095504791f640f62e18956a07716fc4784b8f974a120c5c75031971e0b645a6502ba05640b657182e5164140ae16e82d915a5069607081a4a04b40d4633446b827a1924235501d89c60f0a80bc57b0b15403e0c3844b02653fe61e9851506ce0ffa7f0c0f715bd3f261fd874d04320e2a3c8c2930f21337e1d18cde8ad303942b44fa1a0d60fea7caccb5078e3dfe00983569ef3066c7d14903a01e240a7bbc8df11a6068c45849d185a20b244e84f5982de386a7a7c2cf05a226a21dac3b51c612f6626a84d717b13cd62088e36844f09bc1134f23880a11e42114f0d8ba63c3264cc68719313c8624b8c609e1b137c19f83ca9c2b125c3f342e7811202341734dd78bae3c6a0b5c16b1bad144e2898e148f8b023c04687c49dff059c0d34efd9fda0d62739c73d1ce5152e20186070a963a5277ac5d119113bce2dd84d70e253bbe77784cb098e2752777c9d709aa2d224ecc9d916ae13444eb49d9899613144ec4e439c8613442658b9a9cd70f9c1cb4221811a023c1104c299cd628b42658c289dcf0b4c26887129dcb12cc17f4edf9e1a154276bcfaf0ecd1a5634a8b648e573ebc3954ed381ca292a768c5b91eed2cc60228b308c77191c15846018c761802100c2cb040131de63b8c508f53007c3d44ecd89be0cfc21d4a3d947a00da765c05d00be018c6a14ec989da20ba75ec0f7030e3b2a5e6c4e1179921be023886e9d7322bc18680749d37226426c848b00ae10ea6b6c40b1ad91d8e29d87629d2b1384220486d882221b2564c5e91591371e0b681651b8d077e1f081de9d1f03640374e73831203a435f4e5984b6085270cc4df0885376e31384d50e2537366e6816b02ca376a6e6cdcd02da396270ace151b65383e7078da89c2b387c0b38e149c1f383c0b38e189117165c4454e63851e0bfa017c02f0691396e07d81309c8f03ec0aa4cf199e20832718c3e51d4538a60e080b284db08fc1364e258ade18826fecc6b06a5372622584889b3b00ec0364aed8c6218bc5764d3f803a34fa6ccc19d028935de04280831b9134fe01983488e5b061c862812e8d671cb43594d3b8b96332a3d5c0e90f5534e64e2899f03b628aa687c1c104b207a261cc105209e04fa619c0bf1e610f8e08583e2981f30cc6078483187134260a68b2d85020acc02a82908f9f0d9c3e745c78b8e2cb263fc4e918fd337e1e883fa99bb1344660469b880a11e434d4cbb824e3da2615c62d0bb619fa60ec3e5072d2ff647c848311e52d865b082e5161d2fbe26f83cc979b3bec21d45eb9ad217ac2d64bbd8bd616ba5d9c1d705512ec62ec8d26975710642364ba985663da25d1c2cd0e252e6631182cd09ae34925cbc68905f92e5631184d705a235da5c9c0590ee12e2607583fa8e2f05cc0ad426b81d609ac1fd87310e2d18e60ca84490c712dde1ef8ebc96eb0f4c2258ebc96cb0f6418383568393084410681c90b592d4e287818b19792cce0858ca096630c0c1b1841f064d2cbe0108396965b14dc2d740e381c601ba594cf9103c92c9e2678712881b03dc2068454963f0df42d64b1b829e41f258cc52b01292be607081a5202e01b257bc1bf01fd2bbe26684830ef91a3e1e9868e8c13139c30447638b8a1d8a292c0a50a49166e2dc859a95d316e47bc4ae789be3f82572c68b1c8917fe2d485fe95c316e47234adf80be3f22175c18905d50f1e02f8d98878b0f1c33a83c495bb061c31c4a4b86de00fc036478f8d1e0da47a0878f0026000c5254acd8c4a32ea55fc6250e252ade26487008093012403b4a938f0a154a53fc057068d29e60d184d10a2d29c62d786e10af50f2e044808f079528fe09d82ac947b40d482348ab8c22184c08a486f81da02aa307c61d0c1e0aaa2bcc5790c4100a60e8802888c3396c60e8c2a879333ec03a40c981163dc40648036866319247a742ef9d6e17f2114c1d320b507860c0817d023a08a204dc281195900a643781e108e600a404d85cd05de0f24198880687931a1c595866107921472198c1e108c229c45b942ef83c211842e682ef100e1a1c59586611c4a01d2177c02908c2173417786871656) (ReplayFast.packedGroup 6 0x7b2030cdb302ba094c6dd825d1b520a5412d8dab003a02fc12b8dad05361bb414980b5028a05741298dbb04ba36a412d8dab035e02cc00e82571b5a01840858da5058a03ec08682070106043c07a803118e208240ac86db1f7642a4281879f07be085c6dc81d508ca1ef2104c15d04a636ec12e8da904ae36b4059806101f6081c0858da5010608241e99098841305741298dbb0216096c6d28dab058a007405f825d1b5206bc0598f311a22034c01980311ffa1c7c3cf8209042e16340ea8fc30a8e15746da8db1060e0e0c1b2803f06510a6e0f99080852b05741298dbb04ba36a4030810b1b4a096c6d582c5035e095c6d680fb040e034c04180b300661bac80d8ffd1fe208241ec858d0535094e103815d0216369404180b3052a36b412a82531b6636a403083e102c24262129c10b1b4a057414a8dad04a636ac16282551b5206bc06980b300663ff4104858d0b2e0a6e7e18db4852b0a546d48daf021a043c01882a120b607b214ac3b71b65081e0859066831f0f946da415d8f4636a4030810b1b4a020c05980f50062063c14a816106123eec10383cf07d20f9c35f8db31b7236d40ae84b503220c1c162829b071d081e14a810f021a31c42b88295061605840858da50f4636a4086810f20e217c403080b518e2163434686210b4e081a346c4650a110c2e14a81610216369404180b3031e1e8c6d48061006641c435f815d06123eec07a80311b720c2c6da84b503220b146d582150b1a0e3c1838db2861736947e180610b1a16a4103c2071b550c260b0810b1b4a063c3d18da900c2020c05990710a050a560b082948537163410a8daa852b36ec0858da5031e1e8c6d48061010602cc63786b107ae41147f88f911fda20642228db30aca3434659835d1b620d7c00a830b0612079414d829500b636bc3468d110f6e0dac3278db70cba264240cce2d07ae36cc6cc87a31b521594030810b1b4a020c059818f208a3e4414988191b560edc66d8dac8d6302d435886450c8e0512358cdbb021636940c787a31b520184087810d016600cc0188c710c4214ec10a8dab035e0b1435882090b2e36d479d8e2c8d63020c0598ffd0d611e8e59987a2a0b731c405a81451c4b1914712500f806207aa3d1c03103d102ce05982511b7515e61b487a31a2102ce778823d006202ca2bbc5770af13bc61268da89cc314341ea85689c7b02d40a047878316425a143c2871c7a3982368c19300be0584368900f0d3a40547d78fbf025e004c6d983d30f0e3bc42af905aa01f05847f7c06d06d236ca368c193000e000c09786d119ee1cf42af87871b653bf60c98da3031e369408580b51ee11e461f0856506b1038e0f980e2871b36cc1af838d0aca36a483a8794871b36cc18183d306be0d647f6874f0f2901966d88db306060f4c031808f06be058405a83e50bee36ec6d3879100ca03c40db838d1b5236ac2b281891dfa3bc23c8c5f71b7636cc6d88d111fde157c3c84fef87a605845594e7381c201b21add06d07c2092c0428e7306b61e462b28cf71b510d6e042824b07c239cc0318161208a3e4435f873d06d202d4842835b1b46111467b8da90f220512739c06302c241147c886bf0e7a0da405a855f0f0e42141ad80151b4611140a2829303ca39ca761c3611fdd0f1e1e38356816b02d46d9470d8e621e520ccc73107f1060e2fb8dba82c303a46d340b5816a36a403081830e1a368c0cc819d1b4a36e46d3824d010603a40b08d1106d2425a655c06d000e0d620b0ccab02c132e61b087cc99571c346d181991b4a020c0c180b51b5201846d380e9049a06746dc835f212d1c361e980b51b52060c6d380e90e1a113c6dc819b1b4a32e4126829919551c366d383d301d21e3c688870d1b6e02f437c470d9b4e03a483f80b51b520a648074161817a1a6207dc0e71b4d02d605e80cf016a3b0c386816101f602d20b0c0cf03d2007c05e8f31016903ee0b085731b7636cc1498da701d203ea0b0c0bd019e05840f540b5819e33a42b98dbb211202d46d350899b460674716508789b21102842c44f06b503ee0c1825107c203ec2278db90336369465c8cab81062b7a07dc3c7195602140078dab06ba157c68040b59a22038406781b919d236cc2b98dbb04a20f8405a8da5033638b205ac0fb0106060c06780b4a1070a4c0f450819e62344283fcff90e621b4283cc3d1060a0e2a83ac30301d20f4c031874f0e623fb41ac855f1a0236ac042824b03121afa839c67d1b7504d612e8dbb01a6033c33e85091b710036005800d02690b0617887790dbe4114160829305421bec6d18da515be069407a815aa0e30f4c6d9506f888a113c0a3506d8316369a835c08f20d336d42378db2a0c7019407880d482b7058c0ad4f8d8312090c3bc4ef1810a09247f84e739b5e0a846d44caf80e632ba386cdaf0542368a237c7a301d2018c1e880870e1a36b4677846f0e9e3fc40c58187030a36e46d18da502163fe48518db68e1b1c346dc87d7199a36c407880e907a20a747988db7003a1f3c3a78fed16ca2dd42228da31c5306740a0470d8fae333407483d10a220fe43a78fed16ca111c14e8db688df0f440748063010e33bc3868db9031611ba386cfed16ca11143868187030a368c1f18da48e1b33bc031808707a203a43bc874b1fda1c340748ff91b6d1c361bc8db31c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64086844501ae013468880271b6e0dc45258db10cb636ac1238db307a63bf441a40279b4e04340268d1108be36cc6dc83690f29006602680f30009005600680b5166604fa002cdb3003200e46d48241009a34440f980fb016a077c002836907a636ec0138dab011a096c06a80671b4600543ef805d1fc5009e01c8da9035e02141e9804d1a220da400c824103e603ec02e800d016a01847f887a12036111401381dc80c30f4c0268d1106d2006401c8da9048207cc00680b50326368c03081dd0de63ed434e80e3000e0504222869680c3064c0874039803203ec0268d1100ba0034638806900c2031411e825d04b236ec6d5808507ae36cc1b481b909e200e42af85750bce19f42cb8daf1b7236d40378b891d8636c201cc04d1a22018412c8dab103a00e46d3406f851632ba030c019009a344405a8db307a633a42af85731b7609146d784f111460a842f38da30b1a19f40c98db9070236d41f28f9c803336b46d9806f009a34440b0836907a600646da90db1fda1d3c0308dab07f6196c666410f85261f1c6d1406183f600646da8db3009a34441b4810f016a04446d483bf04aa39fc03081b70b6a16044458dba822301bc0268d11048e3bf41c0402785260a640a34019821e02d404781b71b5236cc0378daf022209d47aa80270032019c0ea8da3053215f41598858822317dc6dd85f90bf631c433b804d1a221d4c6d5835b1b720f4c0b0806f076a2acc6d8410f9b6601bc0268d11079e043c09a81590bee36ec0888da919ee16042be815b1b6a0f946dc835b0ea636aa0adc04d1a220da40b090db1fda1d3c66f83fb1b620e841a284331b6e3fe46d34111842e0f3c0268d11045a36ac1ad81af0221056613a813580de17dc6dd838502b204d46d44159809a34441278da703120e046da83e51c5904d667b907b0afa3422088c7031b72165c0c7410f98e220a2037c06f1b5217dc6dd85651b6501be2af8cf680cb070c0f5404d9b6601946d68cef02c2369c0268da300de3d246db406f87a6061c1b3844b00de003c7ca406f86ce01ba032cda720d6043c0328dba821f369c05a810f20d1019636b87d71b62369c6d9838d08de36e40328db4809b369c00680b5009a06147b88da4809b369c05a804d1b5a03c48358135021e04446dd8db907ca1cfa09ad0691b4d04460268dad1b4e41ac05a810f1b7601346d687d71b6203c46d3838d0d31043e1f3825720c504360068e3c809b36cc0868db1009a1eca086c3d319de369c0b0800d06c20c0c08790a31b721444086410f86060d846d383d319de05846db8515021b018c6d3800d016a0504222835705e21ce47f686e51fe206a4041810c80df061c22583c6800b36cc6d4824100c605841e780c1001a02d41db8dbb07ce0fa46da8db9010e0c1c2bc906d208a1de47f88f910d3a3fb41ab906f088e0a4c6db80050df2344201ccdaf007201bc6d64039849202140c480e1052601a402e800d016a36bc16081b9021e00e403681111b62016409a403980d2003401c803f1b6204d63b88db507b236ca087c2f1021d04461b28db2821f003405a869d0d461c6c37286fb034a04360ad8da4821707bc059cdaf00df0a4c15086d11b45018612e85731cfd00960c58ce2801b36cc1e98da7004a36ec0ac8161001a01846d180b301ea3be2012c161001a36cc0308da3003a00946d68da70f1e3d2c68840259b6601bc1db8da8801b05840308da3001a00560c38da6801b01846d1844500de36a405980f5053200346dd815915bd0036086806f1b5236cc0308da300be02cc2b2800d1fe23fb480d83b703ca36b400a835906d212cc688400d801a36e4012802b016a021c6da83e5021504360068db9016a034c284406f821a043c0378da5022604446388e25026904360068db9021e09646d58085016609546d680fb00c2368c0c980d301ea00c405a81d90219043e0378da5022600cc00e8025005600c463881e903d615bc82e400d82c236cc07a80611b4600340ca844f016640340ac9072801b00346d4829300c2139c0378da5022600c40f681e9081204d2006c0611b460a646d9810f1b7615940308da3032a113c05980f502c20034806410f82b205840874159806202140438dab1b6a05162d48e58821f01846d180b3032a36cc22780f5196901be0378da900c2368c0c680831b6602cc07a816107a60a6456f410b81960352037c03100de042c07d834f1b59042e0a4806f021e00c40ac825904aa36ac6d6810b02890566037900e821f36cc0308025005600c405a83cf07c20f7c6dd8db904ba07c406a8289022a1064065406f82c2157c2b7857300de36cc6dd83e100c205244558da3031a020c02f80b301ea00cc00e8025005600c463886bf201a1cf4222844f089636e46db810f1b5a1ba414e828920ba0aac6888efb0cba436c2528db506e60192087c0611b46157c2b98dbb0ade01bc6d983e1031a02cc04180f5201a111409a8031028a36ac087820d042e36cc1f080611b460634041805f01660b647e2410f80c2368c041805f021d05160308da30106017c162810f85d6369a037cdb31b760f840308da3031a020c02f80b301ea00cc01880b50526043c6d680fb03d2343c84c86bf01a636ac7d9873d058a206c7e18db5060e06441ae81d91b710016037800503b9043e12a803121050436806810b8526) (ReplayFast.packedGroup 6 0xfe2281cc870c0a340a07fc4d30646140c30186050f1603fa29fc53f18a105fe052852502fe0df47444c338de6162a538c5c10b722a623c6c53b14e11c2e3858d508a933d947768f2684fb09f42a481f68e171c2c3c64343868601542204c1b815e385c027844098231884349c0670d2530362e285fc980b173c7964bfb865e3db25f8c067024641025eec10502812f2e18183269793136425247fb8ba6164a3fbc5bf156d019e03387f687e70fcc7d440698b9e3132033c7fb00d2019c15982a6900719cc2fe47fb90060b643fd4bc587a60d5a5e1c12715852e2630385508bab175466545038b7e140a57bc5bf0a562bda3fbc7f705ca1fea25dc4c709752dde0c581a69667049c6e08e949617045c4544b0589962e8a56fc4d91e412b2602c86fc94b316b42d9825b19e126f652c82d3137908162958204958713842214ab98bde3ae2385c70b0401240e48181c2878f1a1c2fe400f9f2a003c1e34ab38102021c6e84aab81063b02012c5110049292e065851e920706e42c08902947b18943138c1086633bec2204313866228f204dc313013527e62eb8f2c939f0bc47e246e993fe282c50087ed0dd1240e025890292770fa42844903986607aa102c7470aa106be0d78247040922ae2e58543041616ba451c62320b100961e880e9004a33e2445cbdd09aa134c505486d85a629b2431c863052121667a1868c906b2d9c4a64429810a02046f4418389a60c8c21481829053066c1f28f710066412240dc81b17e2170c561481b8b8216fc555481987ce3a8a3efc52b1c7d044e0af886b022611c23ebc6251da11f1e4fc84cb179500be24188a88037006c017446b89fa11aa3dec13b0229127e24f846c8f67031481247a38822325a3d0c1a319b909362d58620849309341248e9c8b6b16d44c24453881613d4229479f89be3d6a34bc1850d2d14fe2df853e881318cc204478f81d23fe2100c5bd04011dee2648d6c8bd717142f54771892e3dba39fc3a320f11cf61e98cb88e4b08c47b0406b8b9e01aa38dc6611a751c5e06c8d9c8e0700ec74746fb888e2dda37cc66116b91bce2e28ac88ddb02046bb46eb88223a6a374c62716151b6e2e2904284cb0fa413246d18b7e3d72362cfc112fd08962e28224871f0e3c72846bf898e2fea359cbc509de2f2a358c0551ec51a5e06d8efe8d1b063472d465b80a60c341dc83488bf7096c2d4821081e703cc1b38bc881e703cc1b683711b1103ce0798ee8823f049408f853c8bcf1a1c6c545b59aae24ea281c4cf0646120c63b44b989720df480e4311891e0c440e244558ba21ad2206cf4d08b905a6270886c823341f40b48c7e816f10143178483099a193c57787b90f6e1d643b08f231e8e11542068045030e046407486c5016d04de09b85028b2f1a2c80845799c12193a2bac4cb029e2c1225dc4071a9e12ec08b8e4e8a7f134c6cf450f8c8a104423345018c463492278c52b0c0112d632e8c94837f189429585bf037e38fa23ac68709b6148a237c4b7027d109e2dc85c1151510262998e1087df0b4c04984d71e1208aa1dfc53b0a7e08521dbc5c31dcd0ed62c38028871f0e3c23f9012871f250423c8942871b339c7898962870314d471b435d88da041425743118822317421d8057069200cc188830d08ce11b40ce813f07de01d4733421d8502087213ec27d21250d6e34282b71bb10d3e02183270d66025a1a0cf55172d0c2e140862086131a240c742eb87a61e3a162c187034d0b063428ffa854b0a944d382c913490a9616782cb139d051e1f281468537007c018812a852b0f7c287844706ae3b5c244425d8f563e5c38e425987b6331212bc323084d095627d851e84a70a0404d8fde84131a040e24207809e02a20f9c687031d07c62768f1483db170c2df8ab883d3145c3bd84b883cb00d4106821304b610920efc4831a0507762e88d8c83b300c400e81d48387012c7b941b7859a340a0d2c4df1f0906562e786871e0906462df85b917cd063e3308c8e83070c8c07f4161868206c20aec6730799056e1408c67039e04ec01b415985020acc5d482f90552015467f4147861a3f0a09ac2d10592275a08dcc1b09de309a088c10d130e25a423a8974821f066c280410d821a3e9c4b1410d89063392085d0330b5d03ee06781ea81e72f241b78d9481c7104476640bb85a6170c04984d71ae102d619a8e1881671b1408d40798c22049c7e38e9480c3129c21e404d859e2b3201cc0371df60cbc74a4027978630146064019820e1c5a00ac903001b0b741728914801719cc0c0400581d201e2001c0031de2000c0268d11048636b4059907a800741c40068da3000a035c0268d1100ba064c0058dad003236a414c80028017002c0268d11004e07cc00a81b91b51009e00280d7009a34440068da3032600643928da88033002c0dc8005017e07a200ac005017e013468881f303d236a2005c00b1b52013400280f3009a02cc688400b852600346d18193000a035c0268d1100ba1c940f98dad0007002c3bc8adf0d3a000c7f7400b800a00346d180d7009a3444042800b1b5604bc32d8f411b621a8c525400d801a00546d4400d9b6600347d78019021a11140268d1106d232cc0c1400d821a00140268d110032009c6d4810b0c8a1a7406b80bb017200346388a4b1b6241ec0dc82a5195d009e3a5869d000a)) (q (ReplayFast.packedGroup 6 0x359a77dc4d51df5301e2de8e38976b16ec5da4b4b8b762e0a374c6630dd12aa66038aa91fe52cf65a5853f16793bee26389e8988f0294623416182c20a4277cc4d5098e230a778c64d0b0e0e3a776c5bd0b7623c2774c4730ec93b8660b8ef30996254a60bc8c3156e22f250cca190996305a76bc92f090624d26afcd5f12dd3b46462847d11813b0e4a8847f127d2b261148ac898bf317c01442299666312c199822898171f2c72e81808813076c2044ac9824e2b245994bad8b022eb25edcbdb099e302a760c5bb14f9140e18e85029d7b03a475e4e9b8b7a3b9a0b0c61f02c103fe24180fe88a718d422947cf81d21f3a175c0e105d52a666258a989c5b312c716476598961d92700c6611c011b2e33786ca9567020c5594a3d8c4628f225cc4c50971311e2668c469d1f189438043118c820c4212bc5bf04ad07a626281e883e313140f841df899a077a073c0e71f1900160c580048f9f0f4c3e74d5ba092409a4eac8c71ab624da436c9d5059a21b24eac9d5059626b24dcc9b905a60b2c4ef4e89859a268a4dcca77059a26e2743c2cf059223aa45cc8b905a20b2445b48b991720b3448a4e799cf227941698a7c9cf30b3c16889aa93e339e454582d313e139e616782d113712c9673c8b25059a27c2643c611190d39e616882c913bd396e23f89729cab174464c4e5186563cb2726ce0f196138fe7e38b329c6f0a3c7e54bf780ea051c2384a0d941a132c5fb4e0d9c1a38da0b0c2830f460584638411188e6149c0884e3d969213145a54c079552301a71bce87181538ae26889549413385451284c91411385626584d717cd28b673c8a2d09ae2fb2707c33d065a1e8c2748e14945310ec22184130f4526564ca899705a628da0bfc31902fd276e51482d3157926d64da89db05a629ca4dac2cb059a26d24f6c9ed13b60b445904de991f60b2c49149ed85920b344f64dd99fce26026e8c4e11bb1371e4c084d1118d16662cc89649b770cd46664dab86762a660938e9503a62a622bac40b09ea15d2287c48d0a1d36a66f484d71ba12426486848312111ba63f686e909ae36662658bd297b336ac5ec8da89427366450984d31411366626a84d717b51ba633387ed1b321ba26d3c48d18c9355619e80550885307e6aa8c1e96472c8c16782c914e905ae7078dc702d639525ffce2b17ae13245ff4c219b76369a08dc11b09da308271ac687092e40426ecc1271f7936ae5ec8a10951336ac6ec89ec936f2a244db82cd14e92a2616982cb13b927be54489b7059e27ba544c2d105a62a22716c127166638961488e19867a0cb46384bf1859623b2589cbf118e20a421a0c0bd01820d024e0c9c109a2135c5784a67962629942dc8a66962716f42e08b129b27109c6c98bae9c2338441484a319c6a28c2708c1d920992f467648b589383270426789c4945b39e45164a99839a13a23b2c4e1024e1d9421e8a95882a29ea547ca95151e16ec54c4a958b7a170c5dc4a7194e22a542de8bd09c13175c4344de9944213245024dd985a62a1a6e8c4cb17c5265616682cb132936ee16482cf14e536e60828e289b6f10fc03384d9094d10b62ab842c9b6b014402a818084df13a421d4201840209bc3ae4db38996135c5f24db18f4611025d3c8c9174d042e680810a968f2d1c23e8b4a919323240d18982935326a42e189f4885b10b43104daf9ade08ea6d6c1410555355e6ab896e9b570b3c16889b49b53134c5034da7950e0b2c5904b2395120b2c5914da588fa25c2661cf511985368e7f28980966b0cb459a4d898b7e2c9a135c2df04d50a961528d89059a0b4c5344c25806a00840ea4c1f983e30920e4c1c90b61367e14082b31a120aa26cec2b3192936662648a0e9b2b02f47704d8d9c2a10fc24684fe9b171884337843c9adb13a463b4bf985b22e92417cbf9105d0ab614882ad209d1e8e0948d6c8f171e8c3c58bd09b130b441524b57898e13345ab4bb59de62adc50747a38f1616ec5da46eb8dd6122c1a487a28f430b443d04107820e057a6b2c5c11ac935de1598cba816f13bc05b43ef8b860fba6b6c121006d355e23c89648b3313542638a20855b0414156440d8346103220bc4170b31353e083812a9a770b3c280451d89ce136428e4d2589161e8a28ec48b0a39344635f8c8102ca22a2687c2d31599343626f818e84fb101c13e4cff8cc232320dbc5bf036d33e634384db0a4d2f1e1658acc9257245c16c892a8d671acc27684f5178d33be05284e302f9339e34582fc82ff138c0bf4ce589a2228a206c47d08192ba63c1874115d1338e208859899bb13a421e4ccd8882331620a8413039e31460e5803693a327446288b16997315cc15442378302014c11b4cb589c20602659c441158610442534caf824e2b0c3f380591c99323e1f1817a990f186c2bd433181de02b2033c06706610c4e03383128d63019c35847b380ce1eca08fc067023d056e033815a8a7b019c29e459980ce1662129c06704a50d06033834098ff019c657406f80ce01ba5c9c067172500e6033803898ef019c82e4bcd80ce2f320f0c06703c108a60338228843b019c10e4b3580ce2cd2638c067207d31be033903498bb019c7aa4a7b80ce3c7a06ac06701a900de033803689d3019c77d440d89d210324f1cf4f13c60b4c53d4c5185920b344f1478b8b7e16e45dc460587aa) (ReplayFast.packedGroup 6 0x65425484ae8a2709d40ec85f70b16191483d9065095e15ec29d890508e63f7426181d902be000c48882e5116d12be257861b1ab112be32284ae88870b9449444339a3a2baa20bc6610a76105a218c535082d095e33582fc8007144c69183651b9a000c12b81671c25105e1d48417006d100e1b783691d9d0d2e51c84330b86292212bce1d06ca387a123c6610a763cd2100c0330695058625481428247239c24388de815f048c0578e5d0d321f2c078800b05f9048e0918201048e161409180af0402091c15b825705fe0adc625812702c20a447ee86191de9091e05784a5094e049c563802900a6091c1c3c12709c205ec344879f194e12fc0ea42478052141c7ee4201824602bc123820085ff13842718344848f1a2415b865f0b0a18343098f8f0522049c1a2420182461a2405782010052091c09383870879091e057802902461a241c783450d9a3d6a100c123015e138427180290689048e1008123015e091c15b8b3304af315c25042478d1202bc25280291896049c74a8ccd0c22185c30d8db50cee053441a42018d12050c09180af1666165c1c686cd1bea19da0a1c2b3122d048e05784e109ba128409180af0b0a00a2091c143015e138426e838d02463da45764123828602bc27184e1098619d43448117023a048c17f8c950bee196479180f304ad050e07982b7056602bc27084e3128102be0e18689015e008c15b8201051e091c0a1847308f613643f38443070f185c209805905371e7c1a44247839a15740e9829a828702bc1458689056e08042c584030862050c13a8c8d15723f5a0f1ce7700e9050e10080af05660adc011840300b2162c34481d91fba053432c81430a7a0e843cf81e30d421adc0af8acb06a61b342ca8247031a129c28586c90c1a0f4c2bd83870bee03ac35c44318b1619bc26f84310ae23f72201c0af0566241410080af051e0adc34480230566195c2208ccd0c2e1e7c344818f080626644c68625085e264c489892912fe233429686370f61266655286230c56193c3dc87bb1332140460b8ee11c2926664dc88151369195e05782b70402136432b48ef936a14023c6c5e90f191ace1ce80748ae315c46934657894e03ca219ca49147229344cc84d708570b4c280433389ae343a14dc4e91b6d02be0e180af04021a240c7829b00b210e4219829110a2184c142828318e2197c5c9833318650a6e10080af085619842e28c99094e11ec14d442b840202bc33086890f3e171464c8585192a3094215865f01e60c3c79c86b311dd10ae2e286610f3e063c32b842b086a0a4430e822514b233c45de839691df23bc49f8d91117505666cb8d66815f325410080af09b21a2c0ac8bb909b2149a5dcc4371b820a4430c8c72906b17cc80b415982b206cc48241a59a820dbc0d24159840202bc3458c9517520c3c0ac84370dfa15747ee46fd8b9e2f6a0acc201050202bc26c868b02b231cc2be860d05f20aa20acc0af192a1a2c10086fd192e18440ac46fd840202bc24c8c951a123ac42c542f999ee0be2217c97509ea25fa187d06505fd06961b08d42815f02bc253847b0d9a06942ae868918e632542618d371cc50a6e27f80f31e8d06961008689015e129c23d86cd0f3e325461281a500b20d220d2c0af0b16325410084a7053604a40a68eb1122d02be3448c95040210bc32f85850c1a184c61281a5052204a41a480af0cb23ce41ce80f30d660c3a217cc950b0a08046e08657106a13fc35986cf085e161461286cf034a0e740ea8051153a0c3e18785f7180d0c3e1878dfb177110be00f81bd085e1bf241ac5851b8206ca23dc47b1069370602c84370df91d8e6388f1288f72d9c23d429b9b8210fa13bc6890d3209dc17e42018d120bf4100829b056e17dc66d87630b8e162a14dc6890b8a325417f85f705360a4466d861d0b5d0a6e14d8055155e07526cbc3691d4d363e6c783611b2d3d1e3598ee29e4716bc2d8808f0d25301e15b868505fd05ae0ed816a95db34dc482494b80ae0d2a100c1c3040125061c7894d1292250449f8aed0a7d095e4a589491286250412b893e9223244c48888b5180e23a2100cb9704e20adc252838f0d9a08045d482750bf2313426184a51e46016448b4f239e4212941c780f31cc7252c45d88ef129a301e1698c06922f03cc48242018d12045c1478055051a398c64a8e1104be3c842c284a5071e1b340798c731296250c4a088ef129a245c26182011e453c862ae8f209e83036c7d24d79848e093c6bc4d1d83b62eda399cd1d0e653cde4b3898b12fa1b444ad4f219fb60d2a2bac2cd0ae93c7e019802102553c5616688ea845b08b46cd4eb1850235f632382a89af72e4c18681cd069534761b783691d61346e68d83611a391b1e6bd83611af906ae07081aa865f1b1c1b086c8836706cc7c94161886e0cbc0b0447b930e11ec4ba4f138f460a420d9cf7d03653c26044808f0789366614880551e5d28065ef84cb1401287e26784c909ae287a5dac667176a36644ff4c6189b23182782c47f12dd2b8653784c714d9266e4ce84c71335279e4f384cb1715166e3c28f8b15c23cdc2cd4bdb95b6179a5c4ca2b0996309a529c99f0996294a583c3191711095e2028256899b27142658b0687e72f6c26984cd17d909f63ac827c86370c6c1f94eff88f214fa0bfc8a903ee045c0bf4efd8f96))) (q (q (ReplayFast.packedGroup 6 0x1edc3ea87bf0eaa1ee404a80690046130c56685010b0218c469385d911e60b944ee8ec916c613c452149dd948213c45ad490d944613c44ce48f3a0961edc3ea890b1d922432318d04b0f721d643b787c10eee0254330806909be18c4479904b0f821ddc3dc876f0eb218ac31288f711f2120c01786bf190209f40b289a48c63268c5318a5f14c2120c300c02f0d7e059464044339c02025600a80950cca34f4333802313ba189482587b90b022a9a04ac0950866180c2618309145910ce0118581012a2774219904b11ae1efc3aa85b704ea1a2430089070d1209d482587b70faa16dc3188a4d17c918065788beb0a5635fc30046318f7e1d542958bb10c0110ce4ee80950c6239e433584330c0528b66908a2c8c63151c4f789dd012a18c427285011a7a2a02318c6651a7a18c24eec09513ba22e42df8a1f0c052bb62c0898e93bb008c2c085bf1a7a27245cc89249393272417289dc95d716044db4095812a0052553ca0717462d02318caa705a6281a04ac631012a34f4011858112b118c628385c111e2025604a80148957097c1f7409595d618c401185bf1a7a0254328852d0f721e142a9832315da282430189b90396342c0e784ab0b02304a576cd3d004619842e281f30b0232642618a110c060b345a74aeb804616043158aeb0b7e025469e852d16292bae31586610b8a32642df8d3d0ca22c043dc8ae986462a4a544ca890a012b4616c8922957318bc77f4ab59c5622f2556c55b0b822aae16c8a6a952f24b416c8918951b14ec63b4a8b89ae180a4e2c9c5059a2b42540cbeb09a2281a52ec41317f5296e3238cb88f0f03a43c34a598eca32ba0c6c18d1555293e4c2847d12e529366bf8ec8949334d41d181f68a4f125c29346038c06228a522c3230aa528e653282e514e5139682384e52075140e26984850a05284e2ec8b1e89f313e47608a8a935f170c280419f950226bc55a819f14f104962708125030111e64a7847912a10ece26b83b2815b192403a862080cf02b475b806693e712140fb478d8b8a1e324f7c5810045279e3308c1093832b7c01149bf88e60dea114c12709c208a44cb49bd80e615122bcc62f0af126b65a2838316bd1b1e36388fe935719ec2c58377079908ee33d84b3047515de2bb9032933725fc1c1895c89ab1354473499995d235422a2c1bd0a890a2e3b78f8b0e260a2c6994061824e1384030899783b224e60c08939017a25067b8817a927301440554917981214fc5f5459f8c622cf2216cafd0a7e2bc215fce3500450a2e15f859e80c3008c09384e10eca1234030422984521d9454c828b085924464de82cb1d1124160ed8b5a916b22d449048f5946e290c5228e9b132d23a62c3802291930c8c57b4763839e072c3b148b588fa2472206cdc715c62c3c4e38b09081a2c0a363c8f908fa23d226ac8df08fa236a198c99b099613545274067866217f2030c1cd03a6019c274833b00c115c60c0857102f5100e20186c6909f007c05344ad8c4a12b2426c48d0822389421f48358c3615041a484408fdb16bc2d88541072d18b63f6862d17b11fb63118d030c9e284c3f687b90f762ed2411c0a701de197a3fac2a51c7109be2e089aa82530484094803700e609ba3f3cd3d17b1180e30183868fcb14ac2b5479f8f3e13542658aac8f632d1c23c848316a915c602985708f3f26b426389b08db723e426888b28cd716fc2e088f08cbf3adc1e3465783da2f8a2adc5bf0b8229f2257c4af151a12bc2ad4645994a0dbc41146378b9e184e19a8bee88f734f44f7443188622332219c4331c650bd601a82f486ff11cc1bf847a84df04a413745dd898e135450b45718ae206022cbcbe51a7a2f8a2b8c0ab017a3dc211bc93d059224a20f2c54103ca08da17ac54105e9156e16889ba8a7b3bec4f345358fea213c42645138b8216fc53582e514b913962e0903c895f0b4c16789f2895713a4726443385ba2702218c987034624f21c5c6610bb90e1e3128d6085ff24cc276893485eb171436d85ac85af232449c42999df21f9213bc7c5062508de1ca82d682c30b4c16588b6804709dc011401187160042057c1cb039e2c4a011c271015e0acc0118161053208da157c185030e0d4c7c08594853311d448284fb1d720cba11bc16100460a6415b80af046e12a430b8c49056e00a41c342379ebe201c366416180460acc05786170cc2183417a807480470a64011814389c601a2011c299056e00a40a1829900460bfc1a282af024e08da011c1430532008c05781610a262b920b0c0af05320e7415b816082870a640a182b70051050e14c814305fe0d1409380230d1232340c0834119e9050e14c8143056e02bc1ce8ce709510e762088f7a85330acc14c80750cc224141978eb9028e0f9c25542f59dba00cc1ce4299972e0bd415b82b3095e157414c879f0ff612a448b4299972e0adc0578023051612bc0e681d30862156c15784c30aaa15740e882b320f6097c272847308b60a641a5843313f626fc67989fc886710cc32a894c88671ee43df87050dee07d429a843305a6024c82942998e66069414c890711d2244c45a85c3085514d654b81db14b513965cb80af0046139428f851389fa13ec62e44e5851e02bc257855d18ca2e5c2ad84e5055d12be5cb82b320f60a3c17a82b7015e162c13a85f90bee31340ec85130f3e) (ReplayFast.packedGroup 6 0x12e2c38589147a002c025847b03f6255c46380bb11f5012e005847b03f6151c32c805900aa16040258adf1b4e162435084af165a06a40cf85c10c0621442e086251e16098c49e419f8d4218942a384e50d8e1c0433487bb0eee067c22e88fe895f1a842a38095103623fc04a8625119a0b4c6b8809317ea14ac1c3404b88f6002c2a385810cb2012c02c84af0b12025440d87e311fe0b4c5138a0b142a26fc36844af801611ec2a385810b12196459681a9095e19ac3f38602895f151c40d87e288f7173c2c38659067201441e283cd0bf619cc66d85fc8353199423d84ae8017002c2f685cf0352161c32c45ed953a17142f6865900aa00740dd820d19b624e412d88028de730c458681db14a917b62c3800b8bda00a432c80510bda2a743a980290cb201542c58c250a761bcc0118397070a002c2f54753953a17143a981a90cb11d4e01485ed8bda02fc66a45ed80461a040dd8753041a2a742f68c0c8e3311f46ae42c7859a13b40a7867f0fb21c643b78fd9058d268e3138d82932b0cec54c43b18c4a170c3c287050e263e1c1d8822a922f125c05a47a991b2120c46f406f803634fc3d4806e8473014411c81d48c631ee43db876f0faa18c21efc3d107461e6a0abcfbf1f5e113c1ef8f7f02ad24460118014921b14444a3490989c23332100c01d0401241e6b9839691eb136c1c548c99e22361a44acea707be3ab2448c9030551222e4fe8a9b07df098c1f7479f8c8603ea25ccd8f06d20dbc775448b8c921e7a092c2890249038e24580e283730c6425c410b8372042a3f1c88b1e7a0e1c29587e290db06e421e4851895e3ddc3128a5710a228ec26a8d6514a10be6344858105f11af614086bc90d318946c4485194ae13444d045138c86144c34188948a27031c06185130a0a313a289c6430a2503ee14088511ed2072c07d4851850207641548ce90556033e067814081f70aac15480fb17b90bbe17786988f7b235c19188d88f3f0a2451f47559f0634b2366c62509a6232223bc7af069210fa202c40508ee2242350ca1f1569167e45884cb11b9165e271830882c3058478a88b28ad7193424384c51db225143e886c48acf1344262847d142d04465df811080f30cac03c453f8e562f2a292c6611519049620c87bc813f027c0924513850200ac0618dac887b40cc67b85fc885b198404d86f287e7028c19c89f882b7072c7b48f1f02b50e7e190831f16f50d4e06780d10be10d0630f8312855f2cd45e6427d80c20052114c4ff02363b8a0d4c4e3014234ba0c8c4e3014234aa088cb8b098a2e3203cc5c909c60f2c2928395015d0186011864d012a058c344806109ba0afc802818f0c562b94088864f0f721e1403c8d510ad501e6011850b06be0bb41d085cf032a2b6c33d8691073e0abc0d48fd5080101863448023012a193403c84730322312c270812704e610f465a80610c2e08e20c8c0790d760b9448440798d12008c04a8547032238b42708127031e18ac32787b90f6e1e143ea8d5104e601e42db85bf154a2fb45f38275149901e609384e11896154c71b80790632185c666822884e71a242e783350acd064634480230c9a02542a38341032217142c0862b0c9e1ee43db87850ede1f541f9851304ea0d4c2df82730c4a10b413e8a4d0b3d10b61728b3a84e709cc5ea43f38a8e153464f85290c0e245c31885970a7e30020c8c64d0a8e02541a08689004618ac82588150f6e1f541f982750ba210b42df8191149a2fb2216c0230c56205482587b90f0a327c57643f3a0961ee43c2862b102a0fcc2a38aa5193e14042c0842c86831a2401184e30b9e0e2c0348f1d192221441a086ef0d9a128c204837303b2309480e88af1e76354a2b5c5471e6d15661ca832b0a820c5a293c4e31896049c6dd4433866a2f0a216cb6f05962b12204c37319390d4e82587b70faa18ac2168907149a14fc57d4273949a2f4a0f7c14f0d7d072615c8762812b025400a415189b6149a058c4db03e5025628381c920961ee43128547004602c404a81ef02a22e8c1728a6683df412c3df87550f72189421988f5137224442048aea812b02540e480b10046173c82587b90c5618942c981ef059a09cc5828ddb06a5133656f879e86a73f4456f8c0284e716e482841efa0961efc3aa843313720b4c4ca89110812160453a40b18392412c3dc862b0ad602c40a88bc705ca268a0a8c2e5099902c631581c90ad60254011835f0b9e412c3dc8785074219342a384db0b2602c46358acb04e617642ac85811356366c50981ef06a61a846bc8fe902a20f5c29c456b9fa2277a219d04b0f7218ac21984cb159a14042dc8a7688673f445ae4273a0961ee404a82e50b36272a0e4c023012a3804219904b0f6e1f543df87550b02072469385d904e60b342b58ec9148627142788b628ad7277456742738c562724295856b1a723b2448689c2839310cc04a86610b921a2443480230b023804332904b0f6e1f543dc876f0f0a0724169827311f221b4294854c90db18c4203886c84e7412c04a8e010866172433280230b02072416988f683931edc3ea87b90ede1e145098a531d9217642ac827314be389c1be81c894bf181c2a64a53936621145154a139362211451146319d92284c71344cd899a13443184a2d86321542479ca5309a23922318c4c5138510ce21986612096)) (q (ReplayFast.packedGroup 6 0x54e21b8ea50002054a055c0ab086e3a94000848d12a2054e1d78de1024e081a055c4371d4a106c22280ab06be3a9c181815305b6359c01f827b1da50b6e00080dc82a710dc7528ea706be00041d583af07460eb46f0804f040e39ec0b181731cbe054c7988d6682a70614074844519ae00fc7698af90d3a1a8c03d86e5034e14447568db91c8211340a98e4705923c5a055cea7086e3a9421a8361015509ee795869e8157000466c893f094e0ebc6f0804f1dea02aa10fce291d59071e1b586950e2d04ce3e98d6681df037c7d0809681db000479840bf875e0d3a012c001043e3aec7528e5f1c4605948518ead004a0d7c44a80e90a22041433d8de0804b1a64000c39b1bc203b46b380ef1d4200047568e7b0fc602fc74e8231004902fe02e80851035009601280bf038e0832082c3af1f561ed2065c70d0dcd000600080ca813b0dd472e4001888a0004752809d1ace03c6769869d1f5e035e39e8ea6813b3a9c0008ea501da378402183af088a1cf439a90030731000604e8e7b01ae359c07882f700023aec755400181ae359c0788ea105e2090c0c480011bc2145404088011e81035e0c480011bc2020422287e301ae017401d81451d5614540828e730d3a1a8c7df87790dca0b6c34b8cbd0266397c0b1821990d63902000c7e301ae03b40778d671d4239ec1788189028a3aac082800101cd051613d8ea6820b14543cb8e72804b009404ec3d31d4d009604e8eab028a359c73d85150ad21a1422282191d4a39ec0a28d67004a02e466c803d1c463a9c1758e4108ca118c082468581960092073c05d01ce1a1210cc39b1bc20864012439b873639ea257c3d11d510e6e0a28d67007600943f18e730d3e400c37f8ea5095e0e6a37fc1451ace00ec3f18e730d3e400c05e83af0f6a1e943f041459d4e03b46f0809d1d5600940a28ea5095e0f4c73d80ed1bc2027475587e3017a1f3c3a7874d1fda400c3d28e230732001c1ab844508961d4a1ccc0ed1bc20e6c73d41459cf603b46f087e301ae0ebc02187cf0e9e1d347f6872f20062dd45e58b31012e390420d8e2302c61bfa04ecea7013a37840a283991d4a018c1e983af1cf603c475080810fc6035c121818907490e6675d8145813a3a9c0128e7b1bc2359c1e987e301ae0e6413d874f04b23a940a283f9095f0e841d3847b9c623aa21cdc0d7017a1e943f0809684b30f4c1d783fa813b00943f180d701da359c10c8ea500a60964036803d1c460dcc21b847b013a3c8212cc0251d4e086475283d30fc6035c34e86a70e620fec1ff83a104b109ee222845f05d6390212cc50b1f5e014c1b987e304f63aa46ca823f888a2d9210cc0ed1ace3a9c3f180d7007e01b434e86a70e623ebc39e84451cf603bc75083d300c61f8c06b8cdf07fe3aa4285810f1cbe020c07341458a163652012c0251d5a144473d40259d5a3a9c0128de11cf6020403187e30f0e05141ea87e30736359c0788ea1047e3a74401874f0e9a3fb410c85ff1d520c1c1d38b6504b2113c72f8f811c81051675781451d4203c46b38e7b0fc61e543a783998fc612ba0a2c08100c61f8c12287871cf5009675380631d5a1f8c0778ea11cf605147548087004a3abc1228786804b3aa41838e7b01de3a840768d6700c63ab43f185d910a23a941cc83a104860092428c03f07be0e8c3a7874d004a1cbc10c823f0652266439f43999d52021c73d80ef1d42018c3f183991d3a206e11f8786873308c40058e16828b0f543f180d707fe39ec0768d670fc6035c00280ef1d420304122823f1d5e3a742d4881b073200d40a2481b81de3a8411f8e9d048a3abc04e85fa87370f543f180d70736206a0b3c1671cbd206e3f18716800b01743a7874b202a0014000806c90071f8c06b83fe8fcf0d9c75347e18fc2388a10dc16d04362b723f1c35f02b23a9c1b0805b1d4909ee186827a8fc3058c0b38c931cbd1f166508e5e8ea72f7472046858e961f82088c3d301ca0fe43a78fed202a32aa013c1111846173c01388e91551009e2618753004e1a1415b8c9b1dca0b0a3a9c4c30c563f441848e0c8da73ec4710411182222d5c71e411185b20442368c6190c1a0ad435bc89105851ac62c28c5e8cd7352c7b845ef89c2049c66643c9831e0f2433b45ed8cc2172c5954595898a19a43ba8fd28ae70acc11682f686b70ad4321802306b6160c07d435b86b6008a2b8cd4704fa40aa29dc4e511dd14e6311858720962a3c82b44afa02a1c5a23dc55d0689045630d861d022909a60428268885b126452c43eb856a24421f0c4dd03e50c2e2dd8ac0849726a428041e780460ae20f1c3a319be0c146294105820a01cc358415d8ce205720cfcf4508d1064e13e86470175047e2708feb158610542b840bb824e047c2708547132e049c05d827d0502312c08f81cb1212073c27483191fd611cc0f186210a52067a0a3c5f51ea5047e0a3861b0c2a3124625811f194e064a0cfcedf0ca9064e2a387a6828f067c05d827d0326051c03a4193833e0c2c13e414798920e840f38d130b0215cc7b986b705861b2436980850542018c1f0824b0b2a064c0a3832f0a71051e0a383ea83cf151c2bd85ff0bde17dc7e18e21184906a62f7857a833f09f42e78e5309c2208427481e70c2e3c6c2fa8c86817709f421686470a761f142f4878d0a761984455809f1ad9) (q (ReplayFast.packedGroup 6 0x2bc67a4077800201f2038c6fb1e521c7202ec445089e0f8c7204057800e388c0ce819b1c8239ec72f8165058900ee3e58de080333b4c85383de800f3a9c02b8ea500ee3aac01d80070a160d8c00c841b09b210ec084805d1c82112c6e487671f7e055c34687c51d590176003801909b2015c03b843b0212349420d8ea506063aac1b18e7b052a087a00cc03b00ba378402781c7000201dc75580571d4a0d8c2258019128603741bd401980ee3aac225812d00ba378402b8ea5000e11a427e80190156397a02ec0771d56015c75283630076001c285800107a6017406f807107f2359c3a787811fda2dd472040579d4e01dc755803b00020d9c02b874f202a027475480971bc21c5c1a740978772081a02bcea7012e032c03b8eab06ce0f4c02b80070a160b6c6b380e507f20e842ae834c819700ec78f409d80ee3aac1b38fed01962d9204bcea700ee3aac1b383d30076001c2858001012e00cc1868a5d1d522bd46f080df074e02741fc8d670e9e03647f6823e812f106c75380771d560d9c01d80070002336406b80d91ace025c3a790150e2e37840ca8206812f039403b8eab06ce0f4c003850b012e0fe46f083a102d1036675380771d560d9c17b83771285035e20d8ea700ee3aac1b383d3000e142c22284890ece1da47d7874f16ca3aa428f83e5183a3acc1d08de101be0fe204ec0771d560dc438b86a70e621a8c37280d90076001c28583f907aa3ab46508e5f0d2e39ea04bc03b0002081c03b8eab000e142c0728371008501de000800701ba359c2858cd91d4e01dc0ac83d301ca01c47528437012e0e8408883f90abe1d3c80a87171bc20f0426d855d190a162a04bc0711d4a039401d80070a16000457a8a7f1bc20c3438b8ea90d4e0e9c0cc40779d4e000406e8d6707a601dc038c03b000e142c02e8ed3214e1e6a01dc0070a16058c01d8de1009e05cc73d8e5f030a01c475280e9034e1b8c80a8ed301da359a038c03b1bc239ec0b98e5f030a058c003850b01d2069c37387311d4e0f4c038815907fd01c675383d31cf6001c285816301d2000404e8eab06ce01c2021c3a1077212bc1fc403b800e058c28580431d4a025c6b38e7b02b2036438b803b0d463ab43728b76812f39ec00380431d4a025c000809d1d56058c2858ea706ce0f4c038c0710f023902038c187058a112c03886de8087010c04bc0db1cf5010e0b180070a16000402180491d4e0d7c1e981048087058c3548d66802f1c5c06c8678800f005c7558399002e3aac003835f000239ec02187811d4e390422583d3030e01c43a5878e80e33ebc7df8357002604c2021ce7b01ae3a9402b80171d56359c021809700e2378204bc001040e0ee4754808707a241940738ea08087359c73d80431d5a035c752800706be058c01d80f51bc100ee074803b0e2e1a7c8018097198e0e8423d40f582c6359c00b8eab02e6397c0c287ab0dca3a9c34780cb888a0bda021c0171d56001c000804302c603d472087811ace39ec1af80cb16a503d600b8eab089204b428684e701e9010e00b8eab0a1a139c06b8ea500ae010c7978e41089203d6234896c80e3010c6a78167118900163ca818b01d21d3c3a88005202a1b9438b80710356378413080f1a0ca3a8206bce7b0632005c003800101ae39043c0837a81af035c16d8d6681af005c755851501d2001c1af8ed30d461a9c3728731058a058c02e8400802f000400b834e8157216439e401781e23a9473d80e9000e0d7c76986a70e6202ac02e80171d5a14443024017828a005c0a9405d80020e841d782071bc1005e7528ed30d3a3ebc06b81871d4a3b4c353873101d211cc003835f0002005c07a8de1040e01741d0840081eb3b4c353873101d20d7c12c8ea680bb068c7528ed30d4a1c5407480011cda085c0e8872520ca3a741368ea0802f3b4c34f871f0d3a01ec7df803f00ba001c1af8043022e000466b88bf0fd223143548de1009e081c0958d4f074203d472f812f02aa18f400b8c6c815703c47528ed30d461b9473d80e90086000466c81630d5237840b981771cbe06140d385111d5a051405584a281e30dcc003407786e63a92003c0430002001c75280770092359c250844501e1005e39483050e7e0e241948327002e14b420388a904fe182a055c1dd191101de7558043100e01dc3408d0680ef3aac021838c800f01dc0218007071a3aaa03bc0430942001e003809d1ace001c75383691cf605144868eac800f11147538eab00ee359c05583a1000e39ea0e3cf2f1c81001e1e9836b0f9e1d3c7f6901506ae001c73940ab9d4e0dac021800114fe0c3475481c716ca378439c8af502e61b9473d81631cbe06143d5407780ae000403b40439d4e02ac755839901563aac1b38947008602ac7558ea71cf6145417b896c82d31c5c353873102d2111c7568e7b0f9e0e9c60e8ea882d31c5c3518721038e1224754850d183a3ab2021c35f01563aac20d8001088a3a9c02181690fa60e6a021c0ab1d4e1f44222835f1d56106c00082071bc2010c75283770737359c347872109120e6628a8e7a80871cf402183af0a7d0bde223844b1d5a054e6dc8e408157106c00084371d4a054c05583a105ee0d3e06e8d6685ef09ec17b4153869e0e840a9434f886e3a9413d841b000201246b382f7807e3b4c34f871f17963a9a13dc3611d4d) (ReplayFast.packedGroup 6 0x1b402b857d06a61734343807d0bf901b603b806d0b9a1a1c03d893b0bf901de474807680fb01b403d407789f6014c02b806d09fa15547ab807500ee0052036c1d100ae161c01185cd0d0e09e42be806d0bf901ee2c3805300ae3d5c03a81d100460e1400a8ab10aaa01de10e850880a716141da84db00ae074402940718b7a1402036c0c5018e17c202bc68711ea074c2c38f730b0e161403681d10b9a1984595834b0d0e2abc2e685fd0bb216142c3805700da250c3308b2b03a2008c4f18d7500e2412c3db87d500ee01ec622824a80f7412c3e187270f76188c03d888316e2221483b87db05be1e1a03dc4d70b861c0203bce97152101c65dd8a9b13fa2de4049826318fa222a036c5850b0e015c0368bc903e501b6343818f155e1a1c2e685fd09b2161c0798819068e074417a405d870a17aa02bc5870a6e1984110821d1221014e2e7855d0afa3ee40288822808f28c40018a7080870a1453d404185961c2201fc2cd0e1100f67c78e9f068900ee2038630804b101c0bf40198f221594594873a802f136c642401385363772007c81d0001001e2e087b90f7e1f0c3c2870507621bdc3938f87045607e483b803f02de005a002c6f10e05000673d8001001e062c03e80e90a22378400c8ea5000e0e8457a8163034e0014371400780760016009807d1bc23a9c00287cb02b100160028ea9060e40547f680e9000e388c5e2802520aa359a01dc00f0a2203a40028ea90e9e3cca00cc01300fa37840078511000a3aa400c8efc80273a9c1af807d1bc2003c28880e9031600147548001060e00ec75283731d56111c5e287391fda1b943a780130f5500ee0028ea9060e003c28880e907b60e8c00c83f91ace1d3c0128fed178900960078007088e017422780251d55003e0028ea907a2003a009c16300862bd2007c00f1d56001c71185150026359c01e85688027003c75580051d52001c7118ea700263a941d180b30075004e1bb801280770e8c598401380fa00ea007cead001e004c03e803b02b1004e0038e231d5a01046b3803d01c201b435387310d3a01ec7df9015002600147548ea707b2018c043807d1bc2014c02b8e4101ee061c0978779008e066c72f82e30405015e756801300fa37840298ea7000e388c0208d67007a0384036869d0d4e1cc480a819d0312011e04480051d520f64031808700021de411e824301aa3a841f48eaf04d23a7403883fa8083004c00780768027004c27f8ea5001e00147548ea707b2001c711850b01d20e8c00c83f91ace1d3480187a50075004e75380051d52001c0098e22801f3a9c0028ea9000e388c1af800f09fe004e222845f16ca015c720400f86e63a940028ea90a1600641bc8d66800b001c7118e7b000a004c6f040059d4e39ec0038e23017e3a940078e5f010603e40c2816500820014000823d04a209241218eaf1d4216a4117884f041d0016003800f000a0eec0bd404187a6018c0748045026d003e04b8047000a02fc752836107a639ec07483bd07760104047800119b2066c06a823d0cee146c087844508be39040c3800e812f001405f8ea506c20f4c73d80e90742001c7118ead013a062c28881a707f205943a78e5f1fda017439e4047800a02fc752836107a639ec07483a1000e388c1f28ead013a062c28881a707f2058c0b2874b1cbe055c10c40059cf602fc75280e9008e0f9400240479cf602fc7528041000e388c0548047088a117c7538e4107a60d843e680579e862b72023cea70152010402b8d6710de011c28d851919fe3d5a023c0571ace21bc10b87dd02c6011c1e98063015239ec07480071c46043c72f808301f2061467d84b11d3a16a46708eaf1d4209444e74057812e02a473d80071c46015c285810f0d86397a02bc0bf1d4a3b4c35186e5015239ec07480570a1102a673d80e9017e3a94002cead0316144404e81a702c61f746b3836f0009027675386df012e02fc75286e3202a3b4c6b38fed1d5a39ec02080070e7a01740ab8025804a390204bc0bf04f63a92038c3a119c1010604e8de10082011c0658ead1d56001c71180011d4e111c03880a907420ee4752873d0e562cc2038c0cb1d5a3aac75380071c4602ac72f80f9013a37840b18071012e3a92020c0cb00823ab2065c0cb013a37841dc8ea507423aac0038e231d4e2cc4397874f0f9e39ea065c3e5165e02fc752809d1bc2000405481631cf6001c7118eab0156397c07c818504b902fe04e80971bc102ae00380ab1d5a066c05f816310c502fe755809d1bc202ac75683e51d663a940038e23083e01147c08e411cf6145475e40b38e5e1d3c3e740ab9d5614340558e7b031603a40d386e70e621f9c3ca40ab813a37840208eab0a1a0f540038e2302c61f741d083b91d4a0db405583f90e9e3f3c31c8218815702746f0816301d603c204ec0071c46004c73d407d800e388c009c16d0025010675580071c46359c01e8e608027037c0038e23008201f4755809d1d4a0db420f87b5017e1ab400980b2813b01f475580071c460104753836707a603bc1d083a71d5238c475383d31d560004756850d0ad204ca03ecea7000e388c02083d300fa3a941d7836101dd01f604e800106ea01f204ec0071c4601046b386a91d4a056438b80170d4e0e841d387311d5202747188eac813b1e5473d409780020ee457a808f061a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e16780068163008c4954079823202c4081866100f102c6084811911ce02c408788e104fa0444091c28102860acc35b41098162183403c8143022101e608c88e7016201e408788e111ae040c2e28b2b11be21a463c4103821e238446b85bf11ce348447240b1821215fc081833111b222c403c810f11c2239c82585010f7216fc2dc876f11ae239405888d111be07bc46e410982060cc446c8079021e2384471811911ce412c28087b70d9a16dc2e085b90faa235c46788e50cc2065446f87a902121a2413a8a4d11b9042646f810f11c2412c3e187270f821ddc03c85010b8222c446981091eee29e417984f304d504662c481188207040c08cc02302232b5c46941098c9a412c3e0877711be048c08441038206162447341038206167c03c810f11c2193404a82b3209614043e085bf0eee235c3e88adf11b6135446f8f771a61040e2c488e70b3e01b482587b90c5601e408788e10fde228c56685bf119e235c52e876280f3043c4708665020601e446c806d0222239c82587b90f0a044c45882cd11a1044e7e38bc280f3106c332810f11c2044447380790f7a412c54987b880f301e446782cb11a101e608888e7021e238413e904b0f721e1408187ef11a20b2416688d311620acc6a880af00f22392088c5890207008c081410f80a6161408781230b0e2352087c8e70caa1f043bb88df0b0e00a401181099eee320446e41058c5e193c3e087771a623a340c485e50bc63f32081c8d30592234207cc411037a04a207ac62f0e3103c6263810281df3cc43308eb70b023dca076c3ed0635039e330827681cb14dc41a40e19ef2044a06ec37f100d036e02c8d7a81b330dc58840d78b76347a06ac33f09be13a46d840cb85660bea063c3350fa2125c0a8815d149639b205fc7cb00b60f32003c7b904c6001c56640b3856a190c140805b0586333a04ec6cf00d101b624d848d00ce25d424b898710720dcc03684e11b56049c4c689090c4a25fc47f85c10b2a0b2c494406d80ce126c03680b311fe170404e40b380da126c03388cd091a25d424b898709de11cc0e8898d0b7e16e44ae899309be2b9c184837d12fe24f420581a303d101b6033849b119a12344ba80b303a22634312806d12fd02ce033849b092e28bc466848d12ea261c2778635106e20cc239835f11fe0b4c2c3898d0c4a1e846608ed5127a0f5c07481a104a21a2417e84ab074902762c3898c80db15d449440678b0e019c23986550f7201b4246809d118e248c4b7876f163625e204ec0b31aee0272059c06d01532b4449b409d80da161c48782e5124501ee15c8e2c80db01ec573837d00da019c23986550f721dbc246900712e63bdc4be4097866a137c2468127029a06c4647870e80f701b403384730caa1ee43c2848d00f6064c3158d5112b62c644c7407b8caa1f043bb87b90ede1e146a8897312b6232c434811912f901b6036806708e61954246807b15ce0df4049891d05b224c2049c7b90ede3bdc047c91f05b224ca03dc06d0b8a019c239865500f6064c54b84e10f721e142df8e3f024e38dc2a58c9f0c3618c44bd407b8f7222e44348a9680db1714330806708e619543db87d50f721a2435a862b00da01ec13a8a4d1db2247c4a981b7118501ee2a384e502c2339443488bc80db1a246864067892e01b4330806709be01a449a807785b22482033c473092e12344b6845d0f721e142c3898112aa16fc0338935172a23140c98c9f1305019e4aa85bf00ce0182036c49700da161c4c0406d892e2614246896d0c5e11cc40a406792aa24845cc8d771189015e796867b06f5014e343806d0b0e161403d80530b9a1a1c05580570afa023c2c380930aaa01dc04b88e903a2019c0e98015141201b46349019025638e429a84f9043a0b646358c8b13bd025e01181d113e101de04e80ab00a6023c2ae80930afa01dc2c380570b9a1a1c01181d100ce0a9405980a90a72025c0458d45000502ce331862c812f1a1c02b80530b0e15f404985550156008c00a82810b9a074403381cd03a601b4054809718d20c4c095815f1915025e0298057011e161c01181d10156027415285390152188c04b862b0caa02cc3dc8d0306aa3bcc2de8a9e813b01b404e40b3811e15f402988a30b762d0416c8b84815716141da40a9811e024c2be858500a60ed405489ff142202ac50740a98b0a0ed4029808f0afa161c03680a90ebe1f0482540a9815222f418e89f713f602ae1c18eda815302ac0548a0313e627d2055c9fb13e6288a054c5bb0a66176c05489f7090a140c7b587b91f16167415d89d6811f024c2be85850b0e01b4029805713220ed40558a35141627f450a8a27011e0c7418587990eb602a2055c0ab0b0a15f4049858700a6015c0118993127a0b444c889690b76268c3b582d9135a0c2a055c58500a62572054c1f7013b11cc28f409780da147c2c385850126129404b86491221025e04985850b0e129404b806d08e2106436c86871c8a02742be85cd00460a443d681cd087a0ac204ec1d30255025e04b828d012616142c384a500ee1b242aa845a812f024c2c28587094a01dc36485cd165621ac364855d0aaa116c04b8e8b1c5e39bc0d981651175025e14f81e6812701b426c83fc811f28d45138383141501f64cd899280f7148c5e4851e80ef161c02b85cd0d0e15f436b82ee80db) (ReplayFast.packedGroup 6 0x45602b847302061d9408784c912ad044618c8bc2821f043c31586510f721e146a8897c821f015c0818ee912f1015e81184c908f2043c08484730c9a355c1c785d3066e015a087d01f021e1074810410f82163c94811410b821211cc67c4103821211cc081864d19f21ba2081c10b0212040c31786510f721e140878d511195043e265847f15be2512085c473021e044408a8a17143613240858a00822b044426b84cb17be042c60c41118bba2832087c10908e611fc08784cb204604440858adf1291044626584d712a5043e4618299099222f4463810b94ba3c3454a8ecc821304245b3810b08e6009c4bb84c908662552085c64d098a1b12084cf030ace286423f87c70fb630a42ed858117110066127801881e310441ae40e59312231c0b5890e81c722cc47681a311f103561e886c0817f312c2f740bb859e17043828f59157d024e049857f000d024e0038925017e02ec45b809301aa039449140d581c618cc48f862501aa11cc01d8921000e13b40f88ed50346170448a84b511d502ee49280bb123202fc2e780070d0218cc01d892109c6247c276867f0fb20394491859b031e249a072c585000d038e01d8921098a247a05fc0bb124a001c2ec86811232173c2fe80d5053a197405f85851246162405884730076247c071891b041213fc46440e3864207dc102875c817700ec49080bb07e202c206ac0070582001c48a82dd1ece240205fc03b124213b448f40bb8b12001a01dc0070d0602ec48a803b1eca0b74480403b8176245401d80070d0622e426e8e8719fe249c3338499093a124c48d80b1181624741f584050586175449140bb8582001a01dc0070b1202c40038053124602ec48c831f0076171449387d709a6135c48d842d116d00ee48c831f017e001c66588b709ae06fc01d40bf8cc2249c48f84c90fad02ee00384db017619b405f83eb058502ee2e78017000d024e16088b8808701b4157403b8afe2492012c4d91c1e28a2003c007123a24a401280531242011474689270bb231641be80f5123d009601d87b90f0a248c0128093008623ac422892505020acc011864705f20aa2021c0930d12248c01d87b90f0a174405d80f10cc2010a05dc09304ea1744344803b0f6e1f544948921149a247a049c923004a001c49480bb124222d448a8929000e247416f84ef052600ec3e08777123e024c2058c8118820f442bc80e9031902ee491803b0f721e1407886871246009433085c50176191c021878c817717143308687124600ec3dc8785124a21144758043800e247449486771e0e136448c8ab91235009613e8928800f010c01d87b9004a246400389231252188c0298029124222dc1db81d111d5010e0038587124500ee8258928804b001c4918929004a249c02280531241009600389230a6e1984012891b0ba624a43ff81d1039a087403c81e503a600dc48080430752412c492810b123e076c01d800112421fec15c4025800e248c49487ff067e038c20884df0fa203744908655008a1edc49387d50686247c76485d90b8e10940dd80d4800f24a482587b90f0a02ec13e800719a20e742088921063201142a889270a52198456a40079252412c3dc878501e2198407280bb000e23ac48d892920961ee43b78759123e131c01283f50d75001e48d892901ca09f405d84e300f2412c3dc87590f0a35447fb8927000e0e2c48a868b1752247c35d8b0a81cb02ec494904b0f721e1448c810901ca23ac7fa8f8701620c8c6e8891a821324a482587b90f0a03c66a8892681cb02ec494904b0f7209f433089190502038448d812709c2073c6e880e51ccd03862df8ae8817724a482587b90f0a1ffc45b8095050202ec48c85bf066623ac6a88c9f0396073c4938417124902ee49480950ffe02ec0b088b900460acc3e8815a817722dc494904b0f821ddc3dc876f0eb202ec48d8ddb0b72249c330819512421aec688891e817724a404a88b70c5602ec45184cb123d02ee208864905021ffc2dc85c1124e23ac33081cf1cce279c090813b01c20452022c10918f20114078810f017503c607885b903a2248c82587b70faa0b6449b802312f216042768da11311042607885b90b1a044408c86b112460b64084411998f2011407885b9015623ea088c5bb0b723bb40e8895681e331e43c28d5118f2011432680f111f60ed463c804501e223ec311850b0db61c4c47482a481e303c463c876f0c4607444ab84cf0e26248c4bc8383057a30fa078cc790c46142c0e880f1118e371c5d1892281e30744491858d03a231e431180f10e260b24084c93704ea1b4c69340f183a2142c01382d90a4e008c49b40458c4616f407882cb0e26131410b81090a16085c02240f18c463a6c10b850b008a22da05dc8f711d631e426287f10fe6142c07880bb17f903c63b784c50c56188c2b0877d0bc2177c07482d905d21de436f8f891746053c2c784bc81771934311850b08e6121c36380b10fa23bb45d18f5f116501162de81110c56188c3c287590ede02ec48f84c50e260b3c48a802306be35446f489950d76246c329877d03ee03c4074804503c502ee2de864d0c460b2c1728713004e15ac26285611216176c4bd83b50c8e02ec4bc41118c5613b447b891f0b7a0b2c0ef896105ca242c16c8d7705fd043e276862318f204264618e9b11ed040e4b584cb1181)) (q (ReplayFast.packedGroup 6 0x33604180871ce102ee341849d202102b642d82dd10a5019e6a6866a80ab31ac5654005858220da000c0ad0b163da402a8281005632ec07d80ad1322000456f8271000a053405d8637205212da002cadf1976183430880050ce6019c21d4005991a10d427f811b04523a446d28ba680030d7c7b48cbb01f6183430880ad13220a4c21c8437065a0cd407a868905f231341848ee5191a00042b980571836361475f8df90bf2033400240f598c202ec4168762817703e44ac402b805600cc3b181d8815b1e7c3408f650c863d24161820905023da402a80f50c36183c3d380ad1b32138c77a40ad8d023d947a482c301ea14a47b48117041211cc05d80ac81eb0a0408840bb8d023d942c48f49041202cc0d940ad8b122f3c5e08183176d027e20a8413015a027c01b407b812a0184326807a814311f432a83f10f6e1d84746825108a603d462d835107b9025e08c809700c235dc050809700c2412c3dc80bb0b82085c2a386231a7a0acc1408d091afa26dc5038b271455028604b8061052618ac08c80bb0b82085c2a380a100460acc59682811a1207541af87d11a7a3c3c6be8001035a3b4450e8a2b0c0e14bc74684ef00322022050c09700c235dc08c40978232170410b864d025204ac82587b90f0a04bc2708547024e06042a980a106322f0c04b8cb2825f046409484e1042e151c096c127132d04ae0948119042e193415c8ac8825317043158217054a228c72182d913b1046608c8061042e151c5d482b31a12045c1408129004e1704315904b0a023c3c69e87b90596181c3ac87b1084635f45a74129842e151c13e86491b3e046608c82cf1dae04a408c86550f721e1410b88450b022c8a094c0270b8219340948d3b16e504a601385c10caa1ee43c28bc702320b3c8038f871ad614a43038b170f72009c2e08e3b073e258c5c88b8b0b9218c208cc62b004e170445140bb82c6025416985c1042e151c30184d1050202ec1598d09012a34f46be8b8881770b4c2e0860320961ee43e1872711e6390c05d907681f303e42df811902520b4c5454129823203e4094899f13d60b3c131904b07621ee2094c5bf099e0a94301411981f216fc08c89b30c56133c15288a2823316fc26b860305a223b207cc0f9150e0b6453940f98b860e84078cbe91511036627083c88113022401180c580ca0052061ce0901123b141884089818a0cec246806508223744044802b018604fc0788839012a209a044c5810396031419687a31f7a19cc42684111c320cec044806501b2151432086af0571036603281cb018a0cb43d1884d2012349c24682c101f207ec0e580c5065a1e8c6e887d1082239343508e1906760c6403285d90b4e362c31480d900c219443db87d502322f4449041198ca21edc3ea867f05ca2d842768b0881b3036461a8a33185a0b1c5b640d9932214ac2a887830e6e1f9437980d9023204a40ed82c7134104a616389cc8233291c2788ad881f3072c062832d0f4621342088e4d067a00dc03280f90a0e0ae207ccfbd0cea0cb43e880b9091a35246278139183a40bc2d840f18c8211b2062c48d00ca34946d3837b0dde30e40cf40ad806a172c2a1820b0171022624680650c1a104430c861501e2362a032c06501121f44056832d0d66019414081d1011202b43248411037a12344de8c43027601641968f3f0a1e04f4733850511320a3c324856f055102b62468649082234942338f450dde0dea045c68908a902260e88089015a162a044c1cf0502192404480f90231022606280890bae137c140882119c5022607c841105020314656864903a20d24044808b0881022614080f90c920224045c28f0551022603280c5050213842618411195a07441a486eb01f2399c29480231ee602240948ce3011604ac001884105b220f2095c9490f1627441c341298c92046609d82b0811302246b782531e8a31a207cc0c5050215bc73340c580ca104433781c3058603e40628115851e110207cc4110cde070c161828f1d721102062c6150c92030434c82c303520a845fb40ad8502019420880c501f20cfc08a86151cee02b208ac0f9018a0a042ab8e6681f304541408f9b091e192436882b50a2603e208ac0c5091e0a040328649082219bc21c80730a8a160c02c8476818b123c74986731ec902e62d78e6b0b6501962e586610c92104414081cf15aa091c2a185410172226408a80650276049465482b10cc234042bb85b0817319842088ad50a82150c1408247039e04843d18f3f0172030c0628e7f051e11bc633411598d2104414081cf0b9619244f3808d05ce17dc79140659d8e279a00ec13b0832007409286491ef211c200ec13b0c922eac1b98033003a04844a5401d803a3dcc20c813b051200cc32481150f66122c161838100c9045609d864917560ad402990de8227240c161411188b6319a085c0611b4504262ae8cce80af015c239864d0212042c08881131bb21d940e88ed10d8e16f4215411380a6042c0848f05021d04460888108821704240858111949e396c087cadf0161042e2dc810908e6042c82587b90f0a044a085c10b0b72015c2808ed1059a22d2085c109204211cc56f8cf901620c7c7614109a03e3bc46ab81038a5a16e468b40578216042408784c900ae11cc081895b12a218bc0888cd28213015c2398109020604543b887651abd) (q (ReplayFast.packedGroup 6 0x23fa01fc8e9131a010c4ae85bf193e1d1c00589690f061db4049803f00aa261c4bf82bd0d7d0156049803f059a2334474898d008625742df8c9f0f061d0461e899300fa2b0201fc8e9131a010c4ae85bf193e1d1c005896909a61dfc747400b80862574474898d0b7e1894049800b119a135c01f404381261a242e7804309c6324409182e51225010e01180430fa2110c489802305020acc32482f90559010e4bf8093119a053c344842f05ca244c1598ba91dca041c6fe8e75032a13fa00bc0a5032a1b2c602400b824e002c02a80230091002e1da898d12ba16fc00580b1063e005c8058f3c802f002c0118236801720e41da84e100da005c6aa800b0086076461286930b8a02e202ac06d0169010e4c6807911fe2574312804300aa23341f789c11279015615f8049817624f2021c8ff00860b2c0494043800a261c4ae84cf131a264c29685b90c4a20cc38487110e8e1dac3b6804312d2012447f8ff5095a253418c832500da2f0c4bf807d1f5a233478c80d7187e103c0fe81ff029603b2024c98d1326257402189690b7218944c384cf0e221db4044897509de1dec4bf4043930e133c2dc86251f31005e0e781cb00850016002864d000e0b6400b403d863202fa00bc0172096001200bc80511d21ee43b78005002e00f4030885705ca219201ec083010202141598ba90ae6379c81b8e64802f00140418087061200f4432886100c230fc59682b31752005c490403d800a00c403082e510ad00c634480ca802f020c04284dd020e325432c8e64800b00144028031002e1fca018c03105ba1fe2018c8370c8600f41688081010a0ad414085850afe20ac01885c10a563dd42a6403181020214423826304461c1c37a8bb303e9005e03f881f00a6012401e805d114a001443d82d10b9620dc341803100aa33fc00b84d9111a019c44b405d809220dc341803d0186033402e882505a2019c67f84d9102501760028083010e020443f80ad0b7e30ec191805d0ee5033626588370d0600140418087010213043b9874919fe136405d887f18ea21da061c5cb106e00c402a80171015012641b8683007a020c043808500921e743ba80cd00a6030c2658c3b098212f427380ad05a2168466485bb08ea223a056c8370d0600c402a800510ee02b443c40c3800a0442024c8370d06030c02480cd8106021c45384cb1876130425e889b0a3a2282024c087010a0122061c837010e02143ba8053018601262d18048818700c402a80051102229c45682d10996189433485bf032a224a056c4d9018501fe01e8005100a00140b880fb0db9019e04380810b7e0c8c4d1805d8e920eca01ec031000a20ec16c883e806320dc002803d00ce0ad403380310106021c0408df700ba39c2033c07f00cd00c60188067006201fe16c80ac806303340188ca90c862b2c03f808301023c9c08e82b50502372c6b98a7b0e4903360188ca90106021405d8067056a3992033c06710b502ee16c809280cf0b9442a405d82e63c9a018c0bb006205cc0668f2700cd00c601880cd00ba019a066c2dd216d019e42a82d910a501760408085056a379a018c0bb00ce16ac0188681044a083401a805d1ab502ee01880bb0bf600c405d80cd0422084c0698d28819b02ec0188083010216942d580cd1ba61a042fe82252119033605d85ab0b4a00c434081190106020428885fd044a42346e240bb810602147348083010a395c2888118809315fc41540318176012401880870102381c6ef8511103d012601880bb0102036406883e7025201247c08067196e116433083930b56188407a86430c7e20ac36a812f0199036601880bb01b202040428c7b1f1e021404086ed1f0236fc6f68c7b01ea10a4227812a825302ec018813081b300c405d80810bfe036432086430c7e20ac36a8049019a3e0409740d98bfe03640248cb708b2019c330824c81b317fc6a586610b9603643308f8e81b300c405d80811d4601247c080f5025e380c6ff811906c2305407d87570d0203642c48129111104be09580810cfa38142278dc2809300c405d80830102374c33e8dd4806302ec04180811e7200c405e80d1033606745598cef02f237146de8dcf09fe111424f849500920bac68a40318176114479c80870102320c5598f71196e315401886210a0a020404380851bd6034c1f483bf025e20aa098c081010a37bc33e8dec825f22740f58de2825721e416c885e817702ec565868108aa009c052811901f61d5c094888d10f6218444b82c90c4e1c442df8585114904a6340812910b621dc17284070a922152094c2d90ff9046603b887c81771a0405d40fb81f6044643d82d910c103ee3b68083010e30fa07acf810c821b64238890701a2116205dc17519fe02ea01ec4dd007a1c6c05dc0bb1de903366f28e0b0aca380a05dc0870102021456580bb18f6019c64140bb959612fc05280bb042a01d40698cfa81772b2c7c08087010a328c6758793105233b201ec683010e021401e8acb207233ac4148e44807b001466585890b9e00f426e83eb05220a1449c403d8176033409384dd007903360938ccb0b6e137405d8c0b1ffe03340b980f500f204442fc80fa8223201413187f281f702046f88d1906ca37ca07ac081010a21c442588d5110e22141678263044e268a066c4dd02fa02ec66583eb0106021406682331cc9) (ReplayFast.packedGroup 6 0x3c8a021c01f0c3632fc01cc4df0cc2051a00fc33509be17241e5808f0882105400f8191037600e200fc4df066a110420a85c907860f2c309839500e21f4400f820d019e01ca00fc611003e070405380bd0085023e19a84df0b920f0c1e5839503761e8a021c043056101c630f8c6f009e06c2021cbdd0282105422040298c360d02011c6530005003e34482750ba22934001c08f004616240218015001618ac0018fd1000602b4005800f019a01c404f80530052265401340cd801e0ed45ac40ad815a000c005904b0f721e140e88d5112f102b6537804305b22a0a001c043000602b43258a82815b002c00780cd076a027c2e286610159033602180df174102b65958096813f010c06c40038086074406c800f015a027c05286370005027e056800b001e064c270904b0f721e1404f81f317ce30bc3ef810e813f033400780ad0016312c06e80d7013e037e16c8b5c81bb002c007819317c2309c2df8d3c81af035c16c8b3a81af003c270904b0f721e142df83f1016238dc71640cd815a002c007819300862e7c5bf803d01f902b600780cd0df20fd40e880d716b21744007800b20961ee43c28921015a2d2206bc0cd03a22d6400580cd20961ee459d80e1169103360e882d90ba2003c005904b0f721e140218b9d174224bc33083f5173603fc5bf80ad89c602946238b071f71010e06680d7001601842af904b0f721e142a3800f1a7a367402185970159035e00580cd00c2035c06dc2b300460be435e40d7801e002c06680610566315c6bb84ff0946408c77189ef023503364bc80ab001d021e33081cb0625003e0078589010d0326693827501de1ae2007c00f0015021e011800305a9003e04380030b0e412c3dc80cd001e035c06c88f701922b3206ccb5905b22e7206bc0870502000c06b80cd05661a2418786371c21021e04a808701a7161c04040c98cc6035c066862b012a412c00187b90192025c7e880c71dde034c16c8e010a79035e06c80db0d42014c6d48d3d005a160406b40db81b2003c28040d9810203342c380ac81af36cc51140d3801e28946ed8c02819b07440668095010d0336066864d05b2001a066cd9d1265032626686da818f031c48b400f819a04d406982cd14822c740648b5f06b6003c2bf8905159d032606982cd019a2d6409a8b1d0192367404a40d3819204d406686670cca210c4f48a2101a6289c315809520960a045d48b2d0f72045c0e587851e1e34f46a885291446289420b86470cc2285c310869b007e283a069c99d019a0d6c007857f1386076c51140cd83a2032606489b1059a29ba064c2cb05a6275a038c2cb00e1030e6ce90610b72248c2dc8d9d016b0b6449b40b384de2812056c65703da170455040999a4e17644c087db09da021e58482e516b102166d1809717f9020e052866108121bf200dc4f3003502060118003002901fe12180eb003500ae23e802a80fb101c27681b903ed01ce370870e80df2d2c5d7406791f616f44c5405d925e131c541405b89ba33fa02cc4cb0e2501060208da880ab36bc0e58e588093096c6b48722808f1624001402d800609f2002c0050a4100ae0028104803700141d24013800a3f12001c0b1005a0a3c00280130386015401680590092016c3aa802b056a0a0414981950d0e326433b84a50a3212e4322818b000606d42fb856d0bd21ccc201905f08b6090407586091fc20692001c04900b2016c02a802d0d0e19dc28c82b519321294634802b05023edc2618b2b032a014c0e180130bfa0a1c832801b039e00dc06480030fd5006e832825f08e6008c1c28ab1072e3e8c619804700061fd400d405b805a070c024850b00260a4c2fc8755080603ac02d82a1034a03dc32282f10e59016e0098049038600ac02980550cea19c401682b50be60a1c11c85f9080603ac2e881d900b2016c149857b0e66186c84384a5088a148c3aa850b214619140d281870f12086c68d402b805a012415a802a80b718443249087094901660e1801301e501560e18013065d012601682b50026012430b866f00aa04542544055802600b415a80490cde0374682836119f901260098049038603ca024c02d056a004c14084a7095201947338023094e12a41ce81c30c8a1554024402d8026070c0d9402b80a6162a009c0550afa0154009802c803726ec4f08a330e1628d2009c64700560a84009861503523ae2009c02b056a0a3c02c8647050201cc084806f0026006c26f81950bea0a1c0ea805d19b900ae02c864700b60a0416180730212296c0158287003600da02ec065094d004e02c801280ab15742c582b50d0202cc0e2879e809310c4071809713a900b602482b5005a191c14b402d80920ad414b80590502157401682010f92036c03a402d8aba012402c828f056a016c76582810036015410b8065039600fc0168b930cb60c3469f852508ee0e8479d84a70c7606542c888af0ac6423c1e783e70a9e42f406f809880ab0164140814d056100b6024855d00360a3c14081cb005a34fc03a8c7e805b00fc15a80650f5e129c03a819480370164016801b03aa137c2eb882080930a0402486470555012614082ab0c860a5a021cd51185e211455d40419c12166201fc1cf09d1003e15b857f001d002e024800b13de2642005c8e9131a010c4ae85bf0c4a024c64f8747001625a4269803f0082)))) (q (q (ReplayFast.packedGroup 6 0x1a482587b90f0a01cc54b401da0961ee43c2801d00e63544008895b00d2006c0e781cb003a412c3dc878500e6004433083f5017619840b1828120961ee43b78b8110ea02dc49886490052279c08e81250292017a00ed04b0f721e146a88069003624bc00e86650042258c4b3801b20961ee43c2854d0c0e14a42e8863100050076034892f20961ee43c28d510022006c010801d12c50086343805b010d00763dc8869129d004613e904b0f861c9c3db87610f721e1400d85d70742085c326808105020d7c00f804900ba007401a803306020cac6a880371e3e2ea402c823b00c216d4592815f0d2200841e283c320ca19cc2fe810104ca00e422283170a5203542a880110e861d147f690a90f9a39f40d78e828073007c1af83a10c9a015c251803900863a62010c021006a0c5402783130945018619580331ca2065467c806b20ca18342488391078e160443383531d0900de1958c9c803b412c3dc87851aa2020401b84db0036007c13e804900ba018403a85d7003a0f0c7e183e720ca0f1a043c2d916a100de00d8081003e09f4024805d00c2007432680490036020413e805d00c2072c03a80a3006e19ec2a380690b6a1a4400f85811986128c1bd40758092006c040801f04fa017403085d70a8e0074796802700d22c94061850080d3367400d401d8036073c82587b90eb21e1418c801d0aa2154c02b86070cc610844b34061839e029427181cb03c1017682587b90f0a354441840598bae08b41188fb902ba0f1433785fd1ad2026c355404980ba0164040801b0cc2065400f864d0946160403085d700d208c40ae83c5009217f2034c23b06f50186259837a80bb020402c8f090036327413e805d003e15640e5815b0c9219840ca81cf051e00a401b813b024a32a4238405d8036020413e80591e12327414085d707860f1405190650ce616043248661032a175c04385fd0c36150c34990330276099423840598102006c3308195003e09f418c805901b6000c02e80610d760b6476b4061a0961ee43ac81f7125e0b6442e405d86560ce400e84e3014a060414780ae803b00746284059810219840ca801f021a020418c904b0f721d6400181f700b20df43308195003e1edc3ea805d0bb220ba02ec01b0632412c3dc87850bae16b4294855080b319840ca8081003e258c001904b0f721dbc77b895e8037006c026c68901960182016c5c51c0202e200dc08f0a8e00b402c904b0a161f0c04b8727010203e41af804d134a21245348a3714d6068c315801f05e629b4121826705c2006c577404d805a01642858097009a0b644d3404d805a0164285808120961ee43b782d9018e007c49781ef000500b60268075005a31e4047862300d2109c02e871280d3013403a802d18f2023c3118069004e0302034c04d00ea31e40478623015a1c4c16c8ae0809b01d4016827d20961efc37b8c790e0a1e14047809709ba0204140835f013e01a402680cd1aa221141318e1b03ea0ec404881d707fa40045f98ac71b7218ea066c2d90901027e04b81951f0e0e8404b850b0b820c64602867b0d920f4c18183f70e9e3fb464f835880eb02c404f80750005027e059809680eb151c0168aa520961eec0478623013e1fdc5558068805b0f84016854718f2023c042809700ea21a4478408589c204b2016c3e1012e171463c876f0eb200b400f80cd010a0b6454240858a8e0334042807d80060b6403e892e819b025c4908a6d090601f400140c7811e025c542904b14fa21a43dc406989ba1a1c040818f20961ee43c28069125e03846a88b8681670204034cc4b00d102b62dc85c10a8e13740f980d11b250166063808f0102033400f80ad00b216fc5564059a0961ee43118059000502b604080cd003e151c05685bf016502b6311808f20961eec0668081003e033c05682d913a5033e2ad80ad13c9033604785470006033c26580cd01ae364c28040d78996412c3dc808f0c46013402c85b901a30b6453b40cfa0961ee404780cf01a22b3416c89a481a30b6477740cf8a7a2b344d340cd8cc2000c04784cb019a14040ca855a819b000c265904b0f72023c02685010b7e198416c819514d5031e04b8077150903066b188fc817b139438940b1803e0202056cab70005029e2c08080813f13ac55b8aa2813b131c280408f8c9a001c7438bf080eb258c0708aa2804b020424b880d004901ce2df8a4480d3125c0344071812a40b2031c0771749004e00984b304ad004e16182ed00ea004c33782351f3d004e36480630cc2085c35c824301d601c467d8f57079e153c00940718cde02947cf4069824e3fac662811e80bf1afc0014051848a093c0fa404f81e60dec058404387aa065c75a82f300fe017c031880f08ae205a01cc4ff0072179c49040398bce0b6449a401f8b12161c31b867b0fa201cc27f801f008609f403884df0072013c04e404380e601c400f84df0fa213fc23080430c6e0144034407380e619c40a8407389be0cd41e58cb10c2e125c52e8071003e164c0e480c680e32654093801f04e615c2036ce4f1e01013e027846080a319ec367404f84fa307a021c2b908623a4201cc00d0819007e00f85d70c2619ec19a806d06f5007e26f801f007218dc5738fc30b0e030406881d900a2029c09389408073161c612401f803e0cd42e48613008606c402780390242) (ReplayFast.packedGroup 5 0x412c3dc8be90a02276c47d80010c463b9c463400d8002029c00780790c9a003415c8e0103b220746ba828f02be0392006c00f0cc20654040800d15be3842006cc2500f20034040800f0c3a0a0c012804b005900360008623001a01c45328af307de271a00dc00101e1005e6408062801f034c040801d0036005c0078001003e2a946d48500803b005c00780011369006e00b800f000226d4007801b00021664280401b802e006a00ccba9022e008a008c0110005005e000898b0ba2005c82587b70faa18ac0078001000613dc00c827501020d7c1e385810bb2197c3ed8e9700aa139c0cb83a1032a136c1f98c630192124444f807e8033005c01d80010169005e02280011301003e000904b0f723e2c001802116d6003c59f8383061602042c08b68801f00840078003003a005c82587bb0002188c6108019156e027459f80b116990076018801c80430074018800f00420fd4000800320961ee43118081010602cc5ff80290e260b244978baf17060a2c2ed8bac8053000416c806e804300040018c21004200a416c8d928053020400f809d05b224ba010d04b0f7600043118aa501662adc04e8bd6803b000c0008015001e2444802904b0f721dbc3ac8ae509ce015c15f84dd09762bfc1728b4c801f00740078d9d000202a2009cc4b017e1384093837319b9003e00a80130216005400086550f6e1f540078b60803b020400e84e1024e007c4cb401d8036412c3dc80010c46009c6f4871280370004033401996d616f45394011890619543e087770f721dbc3ac86008003006c008801d0002186c20980190b96072c01480b88033013482587b90f0a00646a887bb000600843118b250fed0066010904b003a006c3dc87850b7e00f42a94001803a000403d8910800300842df801d0036151c82580650f721e14140854d193e14a400c80010c8e00ac6be40198036007401085bf20961ee43c28081006601a42a983191962153429785310a52327c1af82810f6e1d843ea806505260a3c71b843f1b1a19bc00184730c42191c15182d712e2046c7408e970032114a019c4e11c6e32ea015c1130c4100a6046803e8043008400e8011003600a404485d10326004c5be8b8520961edc3ea803319322e042778c2b170221cc0018e4b014200aa019c661170e000c27a8c2a8027004c0454029812a004400d80211b3a24b2010c2d90042198400e801b1caa004400e801b05da031459c904b0f821ddc3dc8785124213bc23e8a7913a6064c5a0852b145a02fa010c01102060b645a1401d84fa01a400e8021005216fc82587bb0c46000c4088ab6805301a4010892f00220b6459b40218022)) (q (ReplayFast.packedGroup 4 0x3600080311842003c2e2800920961ee400386610c462cac01380bc800b07dc69a8c8107460012004c0b1000e19341da8084800b0f44007858d00f2062428880e90fb63f2402880090009001e00380111b3a003c0088017010200340e580070502073c2e28019051e006c24880e704aa186c2a0846b1f460494628808d05ce17dc3f6401b801e0044006904b0f721d640e880170cc2395400180010d0e01044f685011aae000400d81f7075a255a00dc001206100660088017014e003c2e2868710da198472a8007050236641534017801a004400381d100022fa4000904b0f821ddc4ea801700ca376460f851700c5005e00089d50006368c00b4011801e17140068007010200445968587184a19640ea854301710046008800d0102161c272801a8023003c006800100a607cc261853a801b003c33081950102007c003904b0f861c9c03c80010022161c6d1800d12c62af400c89d520ee2e92006c0010102007c2c389650002020400f85871b46412c3e08777003227540064011800e0004040801f03a2368c6ce89d51302412c3e08777001b3204001400781a600048158007001a142c0008098801b00044c0800d05ca00ea006c001121d001e000800d13020004040801d003e001c4e3801115fd001e172864d000d00762728001001a) (q (ReplayFast.packedGroup 3 0x14003800f0cc20fd403b40098002001c002800f00b600240318009000e001400785cb000619846eb805b0d6a000400687b901761d645c1892f171e2922006c007000a003c02d85cb0cc21ad405380010c9a360460786548013141c002c00d01a60024003800f0cc200040028ad305960b6457183090286130c4d78af2800b034c0538001000a0b945b440058012034c488835f000e003c33080011b020b943dc87bf0f821d6437b87770b8a2cac16e892116421a2435a86bb000600145a6400d81a600240008a388013001c055809300120004003800f0b8a19845958da3001a138c184904b0f721dbc3ac807d17f1) (ReplayFast.packedGroup 2 0x41608001008e0052000c00b000a0744006850b000200446d1800f000619543dc876f0eb200340048673000e00bc2768407022e01b2008c081000e00140e781cb0025003e0008964801b0024000800d001e1a245d2400f801e00142f68006801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32744 : (runProg 6 (evenMask 217) (s32744,get4 s32744 0) p32744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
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
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h31 h40 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32744 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3997 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,Z5003,Z1032,Z1032⟩,⟨(R (R u40 Z2056 40) u56 56),(R Z5763 u109 109),(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u57 Z2936 57),(R Z7016 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4455,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5238,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2253,(R Z6076 u99 99),Z2253,Z2253⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7420 u80 80),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1659,Z5468,Z1659,Z1659⟩,⟨(R Z2449 u109 109),Z6628,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3524⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4883 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1877,Z5601,Z1877,Z1877⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4024 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1086,(R Z5030 u109 109),Z1086,Z1086⟩,⟨Z2157,Z5797,Z2157,Z2157⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7076 u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z291,Z4607,Z291,Z291⟩,⟨Z1375,(R Z5260 u109 109),Z1375,Z1375⟩,⟨(R Z2290 u76 76),Z6184,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1726,(R Z5515 u93 93),Z1726,Z1726⟩,⟨(R Z2503 u80 80),Z6731,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3610⟩,⟨⟨Z762,(R Z4919 u84 84),Z762,Z762⟩,⟨Z1924,(R Z5628 u109 109),Z1924,Z1924⟩,⟨(R Z2744 u61 61),Z6882,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2187 u122 122),Z5902,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3047 121),(R Z7217 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4742 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u31 Z1458 31),Z5299,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2321 u61 61),Z6284,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3412,(R Z7649 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4839 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1756,(R Z5537 u93 93),Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z6756,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨(R u65 Z849 65),Z4955,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1969,Z5667,Z1969,Z1969⟩,⟨(R u62 Z2790 62),Z6911,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4391 u93 93) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1187,(R Z5214 u109 109),Z1187,Z1187⟩,⟨Z2225,Z6000,Z2225,Z2225⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7325 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5436,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u126 Z2393 126),Z6440,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,(R Z7756 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4860 u12 12) u76 76) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u40 Z1819 40),(R Z5566 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2629,(R Z6789 u80 80),Z2629,Z2629⟩,Z3716⟩,⟨⟨Z941,(R Z4977 u93 93),Z941,Z941⟩,⟨(R u7 Z1996 7),(R Z5725 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2840 63),(R Z6961 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4006 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1049,Z5008,Z1049,Z1049⟩,⟨(R u57 Z2093 57),Z5769,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2947 57),Z7026,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4483 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),Z5242,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u12 12),Z6104,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7438 u80 80),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4803 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1674 1),(R Z5482 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6652 u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3531⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z4889 u12 12) u76 76),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1893,Z5606,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6856 u99 99),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4030 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1101 u18 18),Z5036,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2162,(R Z5819 u109 109),Z2162,Z2162⟩,⟨Z3018,Z7112,Z3018,Z3018⟩⟩,⟨⟨Z295,Z4654,Z295,Z295⟩,⟨(R Z1389 u95 95),Z5264,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2294 u76 76),Z6212,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1735,(R Z5522 u93 93),Z1735,Z1735⟩,⟨Z2507,Z6737,Z2507,Z2507⟩,Z3620⟩,⟨⟨Z782,Z4925,Z782,Z782⟩,⟨Z1931,Z5634,Z1931,Z1931⟩,⟨Z2761,Z6888,Z2761,Z2761⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4197 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5127 u84 84),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2196,Z5930,Z2196,Z2196⟩,⟨(R u121 Z3060 121),(R Z7241 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4746 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 Z1504 62),(R Z5419 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2356 62),(R Z6308 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,Z7682,Z3422,Z3422⟩⟩,⟨⟨Z599,(R (R Z4843 u12 12) u76 76),Z599,Z599⟩,⟨Z1761,(R (R Z5543 u93 93) u109 109),Z1761,Z1761⟩,⟨Z2566,Z6761,Z2566,Z2566⟩,Z3675⟩,⟨⟨(R u65 Z856 65),Z4961,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1974 u104 104),Z5678,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2806 126),Z6920,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4404 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1203,(R Z5222 u93 93),Z1203,Z1203⟩,⟨(R Z2237 u99 99),Z6016,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7340,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4769 u12 12) u76 76),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5441,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2402,(R Z6468 u99 99),Z2402,Z2402⟩,⟨Z3498,(R Z7799 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z655,(R (R Z4866 u12 12) u76 76),Z655,Z655⟩,⟨(R u40 Z1825 40),(R Z5572 u93 93),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2634 u52 52),Z6810,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3727⟩,⟨⟨(R Z964 u84 84),(R Z4983 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2023 71),Z5732,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2852 120),(R Z6975 u99 99),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4010 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1073 u93 93),Z5016,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z7056,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,Z4532,Z247,Z247⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5250 u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2273,Z6124,Z2273,Z2273⟩,⟨Z3319,(R (R Z7450 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4809 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1695 65),Z5492,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u40 Z2463 40),Z6713,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3547⟩,⟨⟨(R u7 Z720 7),(R (R Z4896 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1898,Z5613,Z1898,Z1898⟩,⟨Z2723,Z6862,Z2723,Z2723⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4036 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1108 82),Z5043,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2167,(R Z5830 u109 109),Z2167,Z2167⟩,⟨(R u57 Z3022 57),(R Z7145 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1393 u95 95),Z5273,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2306,Z6244,Z2306,Z2306⟩,⟨Z3378,(R Z7605 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4829 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1744,(R Z5527 u93 93),Z1744,Z1744⟩,⟨(R u57 Z2516 57),Z6742,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3641⟩,⟨⟨(R u1 Z825 1),(R Z4929 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1942,Z5645,Z1942,Z1942⟩,⟨Z2769,Z6893,Z2769,Z2769⟩,Z3837⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4240,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5163 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2209,Z5960,Z2209,Z2209⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7265 u99 99),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1516 62),(R Z5424 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2364 62),(R Z6348 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3430,Z7727,Z3430,Z3430⟩⟩,⟨⟨Z615,(R (R Z4850 u12 12) u76 76),Z615,Z615⟩,⟨Z1767,(R Z5547 u93 93),Z1767,Z1767⟩,⟨(R (R Z2584 u18 18) u52 52),Z6776,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3692⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4967 u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5694,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6926,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3877⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4423,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u120 Z1212 120),(R Z5228 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2241 u99 99),Z6032,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3201 126),(R Z7356 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4773 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 Z1614 31),Z5457,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2408,(R Z6508 u99 99),Z2408,Z2408⟩,⟨Z3505,(R Z7820 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z676,(R (R Z4871 u12 12) u76 76),Z676,Z676⟩,⟨(R u40 Z1836 40),Z5587,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 Z2644 116),Z6815,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3737⟩,⟨⟨Z969,Z4987,Z969,Z969⟩,⟨(R u40 Z2041 40),Z5741,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2877 u127 127),Z6984,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z3981 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4014 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1078,Z5022,Z1078,Z1078⟩,⟨(R u121 Z2125 121),(R Z5790 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2960 121),(R Z7069 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,Z4564,Z270,Z270⟩,⟨(R u31 Z1358 31),Z5254,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2280,Z6160,Z2280,Z2280⟩,⟨Z3328,(R Z7483 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4815 u12 12) u76 76) u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1712,(R Z5511 u93 93),Z1712,Z1712⟩,⟨Z2481,Z6720,Z2481,Z2481⟩,Z3591⟩,⟨⟨(R u71 Z742 71),(R Z4909 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1920,Z5623,Z1920,Z1920⟩,⟨Z2738,Z6871,Z2738,Z2738⟩,Z3805⟩⟩,⟨⟨⟨Z35,(R (R Z4044 u12 12) u76 76),Z35,Z35⟩,⟨(R u82 Z1121 82),(R Z5061 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2180,Z5855,Z2180,Z2180⟩,⟨(R u57 Z3032 57),(R Z7181 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4738 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5286 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2316 u61 61),Z6264,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3385,Z7627,Z3385,Z3385⟩⟩,⟨⟨Z532,(R (R Z4833 u12 12) u76 76),Z532,Z532⟩,⟨Z1751,(R Z5533 u93 93),Z1751,Z1751⟩,⟨(R u121 Z2541 121),(R Z6749 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4933,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1957,Z5659,Z1957,Z1957⟩,⟨(R u62 Z2777 62),Z6898,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4350,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1167 71),(R Z5208 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2216,Z5980,Z2216,Z2216⟩,⟨(R u116 Z3114 116),(R Z7299 u80 80),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5429 u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u126 Z2386 126),(R Z6412 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,(R Z7745 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z625,(R (R Z4854 u12 12) u76 76),Z625,Z625⟩,⟨Z1788,(R (R Z5560 u93 93) u109 109),Z1788,Z1788⟩,⟨(R u116 Z2598 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3708⟩,⟨⟨Z919,(R Z4972 u93 93),Z919,Z919⟩,⟨(R u7 Z1990 7),Z5712,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,(R Z6934 u80 80),Z2825,Z2825⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4435,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),(R Z5233 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,Z6052,Z2245,Z2245⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7377 u99 99),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4777 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5462,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2423,Z6532,Z2423,Z2423⟩,Z3517⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4877 u12 12) u76 76) u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u116 Z1864 116),Z5596,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2657,Z6828,Z2657,Z2657⟩,Z3757⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z4995,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u40 Z2052 40),Z5754,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6997 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z3991 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3998 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R Z5004 u109 109),Z1044,Z1044⟩,⟨Z2083,(R Z5764 u109 109),Z2083,Z2083⟩,⟨(R u57 Z2939 57),(R Z7019 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4469,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5239 u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2254,Z6080,Z2254,Z2254⟩,⟨(R u126 Z3302 126),(R (R Z7427 u80 80) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4800 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1663 1),Z5475,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6632 u99 99),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3525⟩,⟨⟨Z705,(R (R Z4884 u12 12) u76 76),Z705,Z705⟩,⟨Z1879,Z5602,Z1879,Z1879⟩,⟨(R u116 Z2700 116),(R (R Z6841 u28 28) u99 99),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4026 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1097 u18 18),(R Z5031 u109 109),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2159,Z5800,Z2159,Z2159⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z292,Z4614,Z292,Z292⟩,⟨Z1376,Z5261,Z1376,Z1376⟩,⟨(R Z2291 u76 76),Z6188,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3355,Z7582,Z3355,Z3355⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1729,(R Z5516 u93 93),Z1729,Z1729⟩,⟨(R (R Z2504 u80 80) u104 104),Z6732,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3611⟩,⟨⟨Z774,Z4922,Z774,Z774⟩,⟨(R u40 Z1925 40),(R Z5630 u109 109),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2745 u61 61),Z6884,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4092 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5108 u84 84) u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2188 u122 122),Z5906,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3048 121),(R Z7220 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u31 Z1459 31),Z5301,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2348,Z6292,Z2348,Z2348⟩,⟨Z3413,Z7661,Z3413,Z3413⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4840 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1758,(R Z5538 u93 93),Z1758,Z1758⟩,⟨(R u121 Z2551 121),(R Z6757 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3665⟩,⟨⟨(R u65 Z851 65),(R Z4958 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1971 u104 104),Z5670,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2792 62),Z6916,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4393 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,Z5215,Z1193,Z1193⟩,⟨Z2228,(R Z6004 u99 99),Z2228,Z2228⟩,⟨(R u62 Z3191 62),Z7326,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u31 Z1564 31),Z5437,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u126 Z2394 126),Z6448,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,(R Z7763 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z652,(R (R Z4861 u12 12) u76 76),Z652,Z652⟩,⟨Z1820,(R Z5567 u93 93),Z1820,Z1820⟩,⟨Z2630,(R Z6790 u80 80),Z2630,Z2630⟩,Z3719⟩,⟨⟨Z942,Z4979,Z942,Z942⟩,⟨(R u7 Z1997 7),(R Z5726 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2842 63),Z6965,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4007 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1056,Z5010,Z1056,Z1056⟩,⟨(R u57 Z2095 57),Z5770,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7035,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4500,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5243,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2269,Z6108,Z2269,Z2269⟩,⟨(R u126 Z3306 126),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1675 1),(R Z5483 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,Z6664,Z2454,Z2454⟩,Z3534⟩,⟨⟨(R u7 Z714 7),(R (R Z4890 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1894,(R Z5609 u109 109),Z1894,Z1894⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6857,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4031 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1102 u18 18),Z5037,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2163,(R Z5821 u109 109),Z2163,Z2163⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7121 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z296,Z4666,Z296,Z296⟩,⟨(R Z1390 u95 95),Z5266,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2297,Z6224,Z2297,Z2297⟩,⟨Z3373,(R Z7593 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4826 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1739,(R Z5523 u93 93),Z1739,Z1739⟩,⟨(R u57 Z2509 57),(R Z6738 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨(R Z783 u12 12),Z4926,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u40 Z1935 40),Z5636,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2764,Z6889,Z2764,Z2764⟩,Z3830⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4207,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1145 7),(R (R Z5130 u84 84) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,Z5942,Z2198,Z2198⟩,⟨(R Z3069 u127 127),Z7242,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4747 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 Z1509 62),(R Z5420 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2358 62),(R (R Z6324 u80 80) u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,(R Z7691 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z603,(R (R Z4845 u12 12) u76 76),Z603,Z603⟩,⟨Z1762,(R Z5544 u93 93),Z1762,Z1762⟩,⟨(R Z2581 u52 52),(R Z6764 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3689⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4962,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1975,(R Z5680 u109 109),Z1975,Z1975⟩,⟨(R u126 Z2807 126),(R Z6922 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3874⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4405 u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1205 u56 56),(R Z5224 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2238,Z6020,Z2238,Z2238⟩,⟨(R u126 Z3195 126),(R Z7346 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u31 Z1574 31),Z5443,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2403,Z6472,Z2403,Z2403⟩,⟨Z3500,(R Z7800 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z657,(R (R (R Z4868 u12 12) u76 76) u109 109),Z657,Z657⟩,⟨Z1827,(R Z5573 u93 93),Z1827,Z1827⟩,⟨(R Z2635 u52 52),(R Z6811 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3729⟩,⟨⟨(R Z966 u84 84),Z4984,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5733,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u120 Z2854 120),Z6976,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4011 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1074 u93 93),Z5017,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2117 121),Z5779,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z7060,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,Z4539,Z267,Z267⟩,⟨Z1341,Z5251,Z1341,Z1341⟩,⟨Z2274,Z6128,Z2274,Z2274⟩,⟨Z3321,(R (R Z7461 u80 80) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4811 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),Z5495,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u40 Z2469 40),Z6714,(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3548⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4899 u12 12) u76 76),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1900,Z5615,Z1900,Z1900⟩,⟨Z2729,(R Z6863 u99 99),Z2729,Z2729⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4041 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,Z5045,Z1112,Z1112⟩,⟨Z2173,Z5838,Z2173,Z2173⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7152 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4734 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1421 90),(R Z5277 u109 109),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2308,Z6248,Z2308,Z2308⟩,⟨Z3380,(R Z7612 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4830 u12 12) u76 76) u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1746,(R Z5528 u93 93),Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6744,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨(R u1 Z827 1),Z4930,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1949,Z5648,Z1949,Z1949⟩,⟨Z2770,(R Z6894 u99 99),Z2770,Z2770⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4315 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R (R Z5165 u84 84) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,Z5964,Z2210,Z2210⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7274 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1520 62),(R Z5425 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2365 62),Z6404,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3441,Z7729,Z3441,Z3441⟩⟩,⟨⟨Z620,(R (R (R Z4851 u12 12) u76 76) u109 109),Z620,Z620⟩,⟨Z1768,(R Z5549 u93 93),Z1768,Z1768⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6780 u80 80),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3694⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z4968 u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5709 u109 109),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 Z2815 126),Z6929,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4425,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u120 Z1217 120),(R Z5229 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2242,Z6036,Z2242,Z2242⟩,⟨(R u126 Z3202 126),(R Z7358 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4774 u12 12) u76 76),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5458,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2409 63),Z6509,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3506,(R Z7827 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z683,(R (R Z4872 u12 12) u76 76),Z683,Z683⟩,⟨(R u116 Z1858 116),Z5588,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2646 116),Z6821,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3738⟩,⟨⟨Z976,Z4989,Z976,Z976⟩,⟨(R u40 Z2045 40),Z5743,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6985 u99 99),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4018 u12 12) u76 76) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,Z5023,Z1079,Z1079⟩,⟨Z2136,(R Z5791 u109 109),Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z7070 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z288,Z4575,Z288,Z288⟩,⟨(R u31 Z1359 31),Z5256,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2282,Z6168,Z2282,Z2282⟩,⟨Z3337,(R Z7485 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1718,(R Z5512 u93 93),Z1718,Z1718⟩,⟨Z2486,Z6723,Z2486,Z2486⟩,Z3606⟩,⟨⟨(R u71 Z746 71),(R Z4911 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1921 u109 109),(R Z5625 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R Z2740 u61 61),Z6873,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4067 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),(R Z5071 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2183 u122 122),Z5874,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3033 57),Z7182,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4739 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u31 Z1449 31),(R Z5288 u109 109),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R Z2318 u61 61),(R Z6268 u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3386,Z7637,Z3386,Z3386⟩⟩,⟨⟨Z535,(R (R Z4834 u12 12) u76 76),Z535,Z535⟩,⟨Z1752,(R (R Z5534 u93 93) u109 109),Z1752,Z1752⟩,⟨(R u121 Z2544 121),Z6751,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3649⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4935,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1959,Z5661,Z1959,Z1959⟩,⟨(R u62 Z2780 62),Z6900,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3860⟩⟩,⟨⟨⟨Z88,(R Z4371 u93 93),Z88,Z88⟩,⟨(R u71 Z1171 71),Z5210,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,Z5984,Z2219,Z2219⟩,⟨Z3116,(R (R Z7300 u80 80) u99 99),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u31 Z1558 31),Z5431,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u126 Z2388 126),Z6420,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,(R (R Z7750 u28 28) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4855 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1790,(R (R Z5561 u93 93) u109 109),Z1790,Z1790⟩,⟨(R u116 (R u82 Z2599 82) 116),(R Z6785 u80 80),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,Z3710⟩,⟨⟨Z926,(R Z4973 u93 93),Z926,Z926⟩,⟨(R u7 Z1992 7),Z5713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2836 63),(R Z6938 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4439 u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1235,Z5235,Z1235,Z1235⟩,⟨Z2247,Z6056,Z2247,Z2247⟩,⟨(R u63 (R u31 Z3230 31) 63),(R (R Z7413 u28 28) u80 80),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4778 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),(R Z5465 u109 109),(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,⟨Z2432,(R Z6604 u99 99),Z2432,Z2432⟩,Z3519⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z4878 u12 12) u76 76) u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5598,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2665 u99 99),Z6831,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3758⟩,⟨⟨Z1023,Z4997,Z1023,Z1023⟩,⟨(R (R u40 Z2053 40) u56 56),Z5759,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6998 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3999 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,Z5006,Z1046,Z1046⟩,⟨(R u57 Z2086 57),(R Z5766 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R Z7021 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4471,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5240,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2256,Z6092,Z2256,Z2256⟩,⟨(R u126 Z3303 126),(R Z7428 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4801 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1666 1),Z5479,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6640 u99 99),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3528⟩,⟨⟨(R u7 Z707 7),(R (R Z4885 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1885,Z5603,Z1885,Z1885⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6844 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4027 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1098 u18 18),(R Z5032 u109 109),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2160,(R Z5817 u109 109),Z2160,Z2160⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7100 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z293,(R Z4627 u109 109),Z293,Z293⟩,⟨Z1381,Z5262,Z1381,Z1381⟩,⟨(R Z2292 u76 76),Z6192,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3357,(R Z7589 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z484,(R (R (R Z4821 u12 12) u76 76) u93 93),Z484,Z484⟩,⟨Z1731,(R Z5517 u93 93),Z1731,Z1731⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6733 u80 80),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3613⟩,⟨⟨(R Z779 u12 12),(R Z4923 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u40 Z1926 40),Z5632,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2755,Z6885,Z2755,Z2755⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R (R Z5111 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,Z5922,Z2189,Z2189⟩,⟨(R u121 Z3058 121),Z7221,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4744 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u31 Z1461 31),Z5303,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u62 Z2351 62),(R Z6300 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3415,(R Z7667 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4841 u12 12) u76 76) u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1759,(R Z5540 u93 93),Z1759,Z1759⟩,⟨Z2556,Z6758,Z2556,Z2556⟩,Z3668⟩,⟨⟨(R u65 Z853 65),Z4959,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1972 u104 104),(R Z5672 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6917 u80 80),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4399 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1194,Z5216,Z1194,Z1194⟩,⟨Z2234,Z6005,Z2234,Z2234⟩,⟨(R u62 Z3192 62),(R Z7333 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5438,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2396 u109 109),Z6452,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3472,(R Z7765 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z653,(R (R Z4862 u12 12) u76 76),Z653,Z653⟩,⟨Z1822,(R Z5568 u93 93),Z1822,Z1822⟩,⟨Z2632,(R Z6792 u80 80),Z2632,Z2632⟩,Z3722⟩,⟨⟨Z943,Z4980,Z943,Z943⟩,⟨(R u71 Z2018 71),(R Z5727 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2843 63),Z6968,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4008 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1070 u93 93),Z5012,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2099 57),Z5772,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2954 121),(R Z7046 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4523 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5245,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2270,(R Z6112 u80 80),Z2270,Z2270⟩,⟨Z3317,(R (R Z7447 u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4806 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1692 65),(R Z5486 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u40 Z2459 40),Z6672,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3545⟩,⟨⟨(R u7 Z716 7),(R (R Z4892 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1895,Z5610,Z1895,Z1895⟩,⟨Z2719,Z6859,Z2719,Z2719⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4032 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1103 82),Z5038,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2164,(R Z5826 u109 109),Z2164,Z2164⟩,⟨(R u57 Z3020 57),Z7122,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z297,Z4679,Z297,Z297⟩,⟨Z1391,(R Z5269 u109 109),Z1391,Z1391⟩,⟨Z2299,Z6232,Z2299,Z2299⟩,⟨Z3375,(R Z7594 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z493,(R (R Z4827 u12 12) u76 76),Z493,Z493⟩,⟨Z1740,(R (R Z5524 u93 93) u109 109),Z1740,Z1740⟩,⟨(R u57 Z2512 57),Z6740,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3633⟩,⟨⟨Z811,Z4927,Z811,Z811⟩,⟨(R u40 Z1936 40),Z5638,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2766,Z6890,Z2766,Z2766⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4212,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5136 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2204,Z5956,Z2204,Z2204⟩,⟨Z3071,(R Z7251 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4749 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1510 62),(R Z5421 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2360 62),(R Z6328 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,(R Z7693 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z606,(R (R Z4847 u12 12) u76 76),Z606,Z606⟩,⟨Z1763,(R Z5545 u93 93),Z1763,Z1763⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6772 u99 99),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3690⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z4964,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1976 u104 104),Z5691,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6924,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4408 u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1206 u56 56),(R Z5225 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2239 u99 99),Z6028,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3197 126),Z7347,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4771 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1606,Z5445,Z1606,Z1606⟩,⟨(R u63 Z2404 63),Z6484,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3501,Z7804,Z3501,Z3501⟩⟩,⟨⟨Z663,(R (R Z4869 u12 12) u76 76),Z663,Z663⟩,⟨(R u40 Z1829 40),(R Z5575 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u116 Z2640 116),Z6812,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3733⟩,⟨⟨(R Z967 u84 84),Z4985,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2032 40),Z5734,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u120 Z2855 120),Z6979,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4012 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1075 u93 93),Z5019,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2119 121),Z5781,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),(R Z7061 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,Z4540,Z268,Z268⟩,⟨(R u31 Z1352 31),Z5252,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2276,(R Z6144 u99 99),Z2276,Z2276⟩,⟨Z3322,(R (R Z7468 u80 80) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z436,(R (R (R Z4813 u12 12) u76 76) u93 93),Z436,Z436⟩,⟨(R u65 Z1704 65),Z5499,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u40 Z2472 40),Z6715,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3550⟩,⟨⟨(R u7 Z723 7),(R Z4904 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1903,(R Z5617 u109 109),Z1903,Z1903⟩,⟨Z2731,(R Z6865 u99 99),Z2731,Z2731⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4042 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z1114 82),Z5052,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2175,Z5841,Z2175,Z2175⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7154 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4736 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1424 90),Z5278,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2310,Z6252,Z2310,Z2310⟩,⟨Z3382,(R Z7614 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z519,(R (R Z4831 u12 12) u76 76),Z519,Z519⟩,⟨Z1749,(R Z5530 u93 93),Z1749,Z1749⟩,⟨(R u121 Z2535 121),Z6745,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩,⟨⟨(R u1 Z828 1),Z4931,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1955,Z5657,Z1955,Z1955⟩,⟨Z2771,Z6895,Z2771,Z2771⟩,Z3854⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4319,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u71 Z1161 71),(R (R Z5170 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z5968,Z2212,Z2212⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7294 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u31 Z1554 31),(R Z5426 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u62 Z2367 62),Z6408,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3443,(R (R Z7741 u28 28) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z621,(R (R Z4852 u12 12) u76 76),Z621,Z621⟩,⟨Z1773,(R Z5552 u93 93),Z1773,Z1773⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z6781 u80 80),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,Z3696⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z4969 u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5710,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 Z2816 126),Z6931,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4428,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u120 Z1223 120),(R Z5230 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2243,Z6040,Z2243,Z2243⟩,⟨(R u126 Z3207 126),(R Z7359 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,(R (R Z4775 u12 12) u76 76),Z387,Z387⟩,⟨Z1650,Z5459,Z1650,Z1650⟩,⟨(R u63 Z2413 63),Z6512,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3510,Z7839,Z3510,Z3510⟩⟩,⟨⟨Z687,(R (R Z4874 u12 12) u76 76),Z687,Z687⟩,⟨Z1859,(R Z5590 u109 109),Z1859,Z1859⟩,⟨(R u116 Z2648 116),(R Z6822 u99 99),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3739⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z4991,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u40 Z2048 40),Z5745,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6986,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4022 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1080,Z5024,Z1080,Z1080⟩,⟨Z2147,(R Z5794 u109 109),Z2147,Z2147⟩,⟨(R u121 Z2962 121),(R Z7074 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z289,Z4595,Z289,Z289⟩,⟨Z1361,Z5258,Z1361,Z1361⟩,⟨Z2285,Z6172,Z2285,Z2285⟩,⟨Z3351,(R Z7568 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1723,(R (R Z5513 u93 93) u109 109),Z1723,Z1723⟩,⟨(R Z2501 u104 104),(R Z6724 u99 99),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3608⟩,⟨⟨(R u71 Z749 71),(R (R Z4913 u84 84) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1922 u109 109),(R Z5626 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2741 u61 61),Z6878,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4068 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R (R Z5104 u84 84) u93 93),Z1129,Z1129⟩,⟨(R Z2185 u122 122),Z5878,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3034 57),(R (R Z7195 u80 80) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4740 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u31 Z1450 31),Z5292,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R Z2319 u61 61),Z6272,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3388,(R Z7646 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z538,(R (R Z4836 u12 12) u76 76),Z538,Z538⟩,⟨Z1753,(R Z5535 u93 93),Z1753,Z1753⟩,⟨(R u121 Z2547 121),Z6753,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4952 u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1960,Z5663,Z1960,Z1960⟩,⟨(R u62 Z2781 62),Z6901,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),Z5211,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2221,Z5988,Z2221,Z2221⟩,⟨(R u116 Z3117 116),(R Z7301 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5433,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u126 Z2390 126),(R Z6424 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,(R (R Z7751 u28 28) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4857 u12 12) u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1791,(R (R Z5562 u93 93) u109 109),Z1791,Z1791⟩,⟨(R u116 (R u82 Z2602 82) 116),(R (R Z6786 u80 80) u99 99),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,Z3712⟩,⟨⟨Z938,(R Z4974 u93 93),Z938,Z938⟩,⟨(R u7 Z1993 7),Z5715,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2837,(R (R Z6939 u80 80) u99 99),Z2837,Z2837⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4443,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),Z5236,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z6057,Z2248,Z2248⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z7416 u80 80) u99 99),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4780 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),Z5466,(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,⟨Z2434,Z6616,Z2434,Z2434⟩,Z3521⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z4879 u12 12) u76 76) u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1871,Z5599,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6832 u99 99),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3760⟩,⟨⟨Z1027,Z5000,Z1027,Z1027⟩,⟨(R (R u40 Z2054 40) u56 56),(R Z5761 u109 109),(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z7012,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4002 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1047,Z5007,Z1047,Z1047⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),Z7024,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4475,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z5241,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z6100,Z2259,Z2259⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7437 u80 80) u99 99),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4802 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1672 1),(R Z5481 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u127 127),(R Z6644 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3530⟩,⟨⟨(R u7 Z710 7),(R (R Z4887 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1888,Z5604,Z1888,Z1888⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6845 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4028 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,(R Z5034 u109 109),Z1100,Z1100⟩,⟨Z2161,(R Z5818 u109 109),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7101,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z294,(R Z4635 u109 109),Z294,Z294⟩,⟨(R Z1388 u95 95),Z5263,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2293 u76 76),(R Z6208 u99 99),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3359,(R (R Z7590 u28 28) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4822 u12 12) u76 76) u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1734,(R Z5519 u93 93),Z1734,Z1734⟩,⟨(R (R Z2506 u80 80) u104 104),Z6735,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3619⟩,⟨⟨(R Z780 u12 12),Z4924,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u40 Z1928 40),Z5633,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2758,(R Z6886 u80 80),Z2758,Z2758⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4167 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R (R Z5113 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R Z5926 u99 99),Z2194,Z2194⟩,⟨(R u121 Z3059 121),Z7232,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4745 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1472 u61 61),(R Z5418 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2354 62),(R Z6304 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3417,Z7675,Z3417,Z3417⟩⟩,⟨⟨Z545,(R (R Z4842 u12 12) u76 76),Z545,Z545⟩,⟨Z1760,(R Z5542 u93 93),Z1760,Z1760⟩,⟨Z2560,Z6760,Z2560,Z2560⟩,Z3670⟩,⟨⟨(R u65 Z854 65),Z4960,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1973 u104 104),Z5673,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2803 126),Z6919,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4402 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1199,Z5218,Z1199,Z1199⟩,⟨(R Z2236 u99 99),Z6008,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u62 Z3193 62),Z7337,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5439,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2401,Z6464,Z2401,Z2401⟩,⟨Z3475,(R Z7767 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z654,(R (R Z4864 u12 12) u76 76),Z654,Z654⟩,⟨(R u40 Z1823 40),(R Z5570 u93 93),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2633,(R Z6808 u28 28),Z2633,Z2633⟩,Z3725⟩,⟨⟨Z958,Z4981,Z958,Z958⟩,⟨(R u71 Z2019 71),(R Z5728 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2848 u56 56),(R Z6972 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4009 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1072,(R Z5013 u109 109),Z1072,Z1072⟩,⟨(R u57 Z2102 57),Z5774,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2955 121),Z7055,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4531,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5247,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2271,Z6120,Z2271,Z2271⟩,⟨Z3318,(R (R Z7449 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4807 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1694 65),Z5488,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6708,Z2461,Z2461⟩,Z3546⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z4894 u12 12) u76 76),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1897,Z5611,Z1897,Z1897⟩,⟨Z2722,Z6860,Z2722,Z2722⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4034 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5040,Z1105,Z1105⟩,⟨Z2166,(R Z5828 u109 109),Z2166,Z2166⟩,⟨(R u57 Z3021 57),(R (R Z7130 u28 28) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z298,Z4686,Z298,Z298⟩,⟨(R Z1392 u95 95),Z5270,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2304,(R Z6236 u80 80),Z2304,Z2304⟩,⟨Z3376,(R Z7596 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4828 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1743,(R Z5525 u93 93),Z1743,Z1743⟩,⟨(R u57 Z2515 57),(R Z6741 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3635⟩,⟨⟨(R u1 Z823 1),Z4928,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1937 40),Z5639,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2767,(R Z6891 u28 28),Z2767,Z2767⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R Z5149 u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z5957,Z2207,Z2207⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7253 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1515 62),(R (R Z5423 u93 93) u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2362 62),(R Z6340 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,(R Z7705 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z609,(R (R Z4849 u12 12) u76 76),Z609,Z609⟩,⟨Z1764,(R Z5546 u93 93),Z1764,Z1764⟩,⟨(R (R Z2583 u18 18) u52 52),Z6773,(R (R Z2583 u18 18) u52 52),(R (R Z2583 u18 18) u52 52)⟩,Z3691⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4966 u93 93),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1977,Z5693,Z1977,Z1977⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6925 u99 99),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3876⟩⟩,⟨⟨⟨Z164,Z4422,Z164,Z164⟩,⟨(R Z1207 u56 56),(R (R Z5227 u93 93) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2240 u99 99),Z6029,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3198 126),(R (R Z7355 u28 28) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4772 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u31 Z1609 31),Z5452,(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R u63 Z2407 63),Z6492,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3503,Z7812,Z3503,Z3503⟩⟩,⟨⟨Z667,(R (R Z4870 u12 12) u76 76),Z667,Z667⟩,⟨(R u40 Z1831 40),(R Z5577 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 Z2643 116),Z6814,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3735⟩,⟨⟨(R Z968 u84 84),Z4986,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z2035 40),Z5739,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u120 Z2857 120),Z6981,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4013 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z5021 u109 109),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z5789 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2959 121),Z7062,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,(R Z4559 u109 109),Z269,Z269⟩,⟨Z1355,Z5253,Z1355,Z1355⟩,⟨Z2279,Z6148,Z2279,Z2279⟩,⟨Z3326,(R Z7476 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z440,(R (R (R Z4814 u12 12) u76 76) u93 93),Z440,Z440⟩,⟨(R Z1706 u99 99),(R Z5509 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2477 u64 64),(R Z6716 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3551⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4907 u84 84) u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1919 u109 109),Z5618,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2735,(R Z6866 u99 99),Z2735,Z2735⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4043 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R (R Z5059 u84 84) u93 93),Z1118,Z1118⟩,⟨Z2177,Z5845,Z2177,Z2177⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7157 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1433 90),(R Z5285 u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2313,(R Z6256 u28 28),Z2313,Z2313⟩,⟨Z3384,Z7620,Z3384,Z3384⟩⟩,⟨⟨Z531,(R (R Z4832 u12 12) u76 76),Z531,Z531⟩,⟨Z1750,(R Z5532 u93 93),Z1750,Z1750⟩,⟨(R u121 Z2538 121),Z6747,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3645⟩,⟨⟨(R u1 Z830 1),Z4932,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1956,Z5658,Z1956,Z1956⟩,⟨Z2772,Z6897,Z2772,Z2772⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4347,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R Z5176 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2213,(R Z5972 u80 80),Z2213,Z2213⟩,⟨(R u116 Z3105 116),(R Z7295 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z334,(R (R (R Z4757 u12 12) u76 76) u84 84),Z334,Z334⟩,⟨(R u31 Z1555 31),(R Z5427 u93 93),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u62 Z2368 62),(R Z6409 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3445,(R Z7744 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z623,(R (R Z4853 u12 12) u76 76),Z623,Z623⟩,⟨Z1787,(R (R Z5559 u93 93) u109 109),Z1787,Z1787⟩,⟨(R u82 Z2596 82),(R Z6782 u80 80),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3707⟩,⟨⟨Z917,(R (R Z4971 u93 93) u109 109),Z917,Z917⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5711,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 Z2818 126),(R Z6933 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3881⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4431,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u120 Z1228 120),(R Z5231 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2244,(R Z6044 u80 80),Z2244,Z2244⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7370 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),Z5460,(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨(R u63 Z2415 63),Z6524,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3512⟩,⟨⟨Z696,(R (R (R Z4876 u12 12) u76 76) u109 109),Z696,Z696⟩,⟨(R u116 Z1860 116),Z5591,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2652,Z6823,Z2652,Z2652⟩,Z3756⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z4994 u109 109),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R (R u40 Z2051 40) u56 56),(R Z5753 u109 109),(R (R u40 Z2051 40) u56 56),(R (R u40 Z2051 40) u56 56)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6995 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4023 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1084,(R Z5029 u109 109),Z1084,Z1084⟩,⟨Z2151,Z5796,Z2151,Z2151⟩,⟨(R u121 Z2963 121),(R (R Z7075 u80 80) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,Z4597,Z290,Z290⟩,⟨Z1370,Z5259,Z1370,Z1370⟩,⟨Z2289,(R Z6176 u80 80),Z2289,Z2289⟩,⟨Z3352,Z7572,Z3352,Z3352⟩⟩,⟨⟨Z473,(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),Z473,Z473⟩,⟨Z1724,(R Z5514 u93 93),Z1724,Z1724⟩,⟨(R (R Z2502 u80 80) u104 104),Z6725,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3609⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z4914 u84 84),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R Z1923 u109 109),(R Z5627 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2743 u61 61),Z6880,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R (R Z5105 u84 84) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2186 u122 122),Z5890,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3046 121),(R Z7196 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4741 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1455,Z5294,Z1455,Z1455⟩,⟨(R Z2320 u61 61),Z6280,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3390,(R Z7648 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4838 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1755,(R Z5536 u93 93),Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R Z6754 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4954,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1968,Z5665,Z1968,Z1968⟩,⟨(R u62 Z2789 62),Z6905,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4387 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z5212,Z1182,Z1182⟩,⟨Z2222,(R Z5992 u28 28),Z2222,Z2222⟩,⟨(R Z3120 u122 122),(R Z7322 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5435 u109 109),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u126 Z2391 126),Z6428,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R Z7755 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4859 u12 12) u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1818,(R (R Z5564 u93 93) u109 109),Z1818,Z1818⟩,⟨Z2613,(R Z6787 u80 80),Z2613,Z2613⟩,Z3713⟩,⟨⟨Z940,(R Z4975 u93 93),Z940,Z940⟩,⟨(R u7 Z1995 7),(R Z5717 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2839 63),(R Z6940 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z194,Z4447,Z194,Z194⟩,⟨(R u57 Z1250 57),Z5237,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2250,Z6060,Z2250,Z2250⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7417 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4782 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5467,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6620,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3522⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4881 u12 12) u76 76) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1876,(R Z5600 u109 109),Z1876,Z1876⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6835,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3762⟩,⟨⟨Z1030,Z5002,Z1030,Z1030⟩,⟨(R (R u40 Z2055 40) u56 56),(R Z5762 u109 109),(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u57 Z2935 57),Z7013,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32744 ok32744)
