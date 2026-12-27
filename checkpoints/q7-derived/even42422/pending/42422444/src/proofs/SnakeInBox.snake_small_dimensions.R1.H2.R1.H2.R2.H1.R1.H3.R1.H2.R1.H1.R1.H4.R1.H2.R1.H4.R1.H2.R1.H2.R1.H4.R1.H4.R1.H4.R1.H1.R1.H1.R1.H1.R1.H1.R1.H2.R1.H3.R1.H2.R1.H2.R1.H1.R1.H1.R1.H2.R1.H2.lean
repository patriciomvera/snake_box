import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s28185 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117015860944044043) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 8412724209487914467392) (lf 125905692565667) (lf 125905692565667)) (node (lf 112163810721930) (lf 6125057705276382412822) (lf 112163810721930) (lf 112163810721930)) (lf 3326221)) (node (node (lf 1155085) (lf 1116978477548617756) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 1117018059967332438) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769417) (lf 122056528822304) (lf 66526963769417) (lf 66526963769417)) (lf 3359063)) (node (node (lf 14161207443) (lf 1116987273641672748) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 828753600028393480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13208400242012121219142) (lf 1044943976341749798) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539327)) (node (node (lf 1302559) (lf 7379562420672666271798) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 6051252709085342334988) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 122059750883390) (lf 2023635) (lf 2023635)) (lf 900825487650652224))) (node (node (node (lf 1597579) (lf 7527046286976412385308) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1026930672914841672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027697860) (lf 792716003695263766) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3522845)) (node (node (lf 139275) (lf 819749693805723692) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 1035951066711900256) (lf 16040452267) (lf 16040452267)) (node (lf 6241755165) (lf 999895885305741348) (lf 6241755165) (lf 6241755165)) (lf 3375461)) (node (node (lf 10256632915856606773254) (lf 1008906378532012084) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548461) (lf 8781442887394336833544) (lf 1548461) (lf 1548461)) (node (lf 128108608659657) (lf 909828291610361904) (lf 128108608659657) (lf 128108608659657)) (lf 819749699241558060)) (node (node (lf 14966841503) (lf 8265060179407863906358) (lf 14966841503) (lf 14966841503)) (node (lf 13490495621) (lf 1044928581433901068) (lf 13490495621) (lf 13490495621)) (node (lf 974903) (lf 122059750981706) (lf 974903) (lf 974903)) (lf 109960223211592))) (node (node (node (lf 10000343173) (lf 7379517370382741323804) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 1035937872572366920) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 122059750555670) (lf 16040714439) (lf 16040714439)) (lf 3440941)) (node (node (lf 1695879) (lf 819749697295401004) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 130856782831726) (lf 1466419) (lf 1466419)) (node (lf 141302345375905) (lf 122059750670372) (lf 141302345375905) (lf 141302345375905)) (lf 3375473)) (node (node (lf 12416360585) (lf 1008916274136809524) (lf 12416360585) (lf 12416360585)) (node (lf 35738356162593) (lf 999907978054778888) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906480301) (lf 122059750768688) (lf 15906480301) (lf 15906480301)) (lf 105557411659787)) (node (node (lf 15100813469) (lf 1008906379203444790) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177416278150) (lf 1071984264059142156) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 140754200477928) (lf 1035940073541779532))) (node (node (node (lf 1368199) (lf 900805693421453340) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 9150593979034708475980) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 1071978767440527386) (lf 6107619411) (lf 6107619411)) (lf 3473729)) (node (node (lf 10805715081) (lf 918828887755554860) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 6493929528659879837704) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1603345245797105732) (lf 8781442903887011250214) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3539321)) (node (node (lf 18143888187405) (lf 136347495612468) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545776) (lf 828743704692031500) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 3014766) (lf 108863999901766) (lf 3014766) (lf 3014766)) (lf 136347495333899)) (node (node (lf 15235063971) (lf 918839883140268096) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 936845489448812564) (lf 114912455598217) (lf 114912455598217)) (lf 17248821441) (lf 123151745499147)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018060974129252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 9150611986836148224064) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458688525) (lf 999889287296352278) (lf 51132458688525) (lf 51132458688525)) (lf 3260687)) (node (node (lf 81000834017446539126980612) (lf 85769021243420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1026943867054456922) (lf 3154468903) (lf 3154468903)) (node (lf 51133398212635) (lf 936839992964333604) (lf 51133398212635) (lf 51133398212635)) (lf 3293529)) (node (node (lf 29139004465171) (lf 9150593961442522431532) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622839) (lf 999890385868472328) (lf 16711622839) (lf 16711622839)) (node (lf 131407277777095) (lf 1071971071664439334) (lf 131407277777095) (lf 131407277777095)) (lf 900805696441352220)) (node (node (lf 2080595991) (lf 8412580088802280210486) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1044923083875680268) (lf 55530505183301) (lf 55530505183301)) (node (lf 1728691) (lf 114362363347012) (lf 1728691) (lf 1728691)) (lf 105559156588555))) (node (node (node (lf 7158066364012550996100) (lf 774704904928591900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 1008916274136957000) (lf 2617548809) (lf 2617548809)) (node (lf 1062963875027648652) (lf 855785094336987158) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3293473)) (node (node (lf 647215) (lf 94563771777068) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 9150621013826612281444) (lf 1450033) (lf 1450033)) (node (lf 123160269275294) (lf 114361558663204) (lf 123160269275294) (lf 123160269275294)) (lf 3539301)) (node (node (lf 84023517546408279781031942) (lf 900825483422728244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 114361558433800) (lf 12684992669) (lf 12684992669)) (node (lf 136355080093924) (lf 127555698294832) (lf 136355080093924) (lf 136355080093924)) (lf 918828887084204043)) (node (node (lf 53330676293661) (lf 1008906378532274230) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543813) (lf 1044931879968833548) (lf 15369543813) (lf 15369543813)) (node (lf 16712130791) (lf 14899871832) (lf 16712130791) (lf 16712130791)) (lf 1026930675532202056))) (node (node (node (lf 11074117765) (lf 8264961085922410414108) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 1026932871938097228) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 1071978767172091926) (lf 123709085573325) (lf 123709085573325)) (lf 3391797)) (node (node (lf 7600842271574581133446) (lf 864785692495446060) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 7453115184498247565320) (lf 12282388643) (lf 12282388643)) (node (lf 1153045214564843680) (lf 127554355396644) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3482023)) (node (node (lf 101165137297544) (lf 1117002666804314164) (lf 101165137297544) (lf 101165137297544)) (node (lf 175926222913568) (lf 127557308579848) (lf 175926222913568) (lf 175926222913568)) (node (lf 909419) (lf 127555160703024) (lf 909419) (lf 909419)) (lf 112159246352436)) (node (node (lf 15100813457) (lf 1035927976967716918) (lf 15100813457) (lf 15100813457)) (node (lf 40136939708425) (lf 828747003763834900) (lf 40136939708425) (lf 40136939708425)) (lf 140754200363192) (lf 9060434006))) (node (node (node (lf 13490004101) (lf 900805694495195164) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577765) (lf 1117004865827848268) (lf 130304007577765) (lf 130304007577765)) (node (lf 14161584277) (lf 999889287967440928) (lf 14161584277) (lf 14161584277)) (lf 3195205)) (node (node (lf 14027071633) (lf 918828889097732140) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 1044917586049024008) (lf 105015777091751) (lf 105015777091751)) (node (lf 128108474425541) (lf 909828290939273254) (lf 128108474425541) (lf 128108474425541)) (lf 3391869)) (node (node (lf 10478164982626875817996) (lf 7114276916) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602263833815416992) (lf 936830095748923404) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 3014704) (lf 127556906319946) (lf 3014704) (lf 3014704)) (lf 900819990092513334)) (node (node (lf 12013887651) (lf 9150503900445091135552) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 936857584076898324) (lf 936859236700815496) (lf 936859236700815496)) (lf 3318163) (lf 126450683035659)))) (node (node (node (node (lf 1335429) (lf 1117019160485757030) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 918844280918343752) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249052438445024641036) (lf 747680007421476886) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3211543)) (node (node (lf 112710479093893) (lf 1008892085552283676) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 125351439925338) (lf 7449468967) (lf 7449468967)) (node (lf 1558296054712582170) (lf 1044928583044513828) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 3440987)) (node (node (lf 10537312403) (lf 1035922479409578028) (lf 10537312403) (lf 10537312403)) (node (lf 12819194011) (lf 828759097586614280) (lf 12819194011) (lf 12819194011)) (node (lf 131407143297191) (lf 1044931881982099498) (lf 131407143297191) (lf 131407143297191)) (lf 1026906486007955484)) (node (node (lf 10805829783) (lf 900819986804178998) (lf 10805829783) (lf 10805829783)) (node (lf 13490495683) (lf 936838891842076684) (lf 13490495683) (lf 13490495683)) (node (lf 958517) (lf 1071984267817238596) (lf 958517) (lf 958517)) (lf 1026926274868150283))) (node (node (node (lf 4630585349) (lf 900805692213329948) (lf 4630585349) (lf 4630585349)) (node (lf 162730942431240) (lf 1117002666804461640) (lf 162730942431240) (lf 162730942431240)) (node (lf 14027448523) (lf 7305766419586253045782) (lf 14027448523) (lf 14027448523)) (lf 3309863)) (node (node (lf 1302673) (lf 94565113954348) (lf 1302673) (lf 1302673)) (node (lf 532529) (lf 792723702222815268) (lf 532529) (lf 532529)) (node (lf 193520556802136) (lf 1071957877390688292) (lf 193520556802136) (lf 193520556802136)) (lf 3457383)) (node (node (lf 819742003734659206) (lf 1008911876090232884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893667069982) (lf 1071957875511640072) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61030076801099) (lf 882802289893998640) (lf 61030076801099) (lf 61030076801099)) (lf 1026915279751708683)) (node (node (lf 10625756967207516225552) (lf 1116992771199778870) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98530627489893313900199942) (lf 122058139861004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2039929) (lf 15571075160) (lf 2039929) (lf 2039929)) (lf 1117002668079775816))) (node (node (node (lf 13221798021) (lf 7379562406379015110684) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458380) (lf 1008918473160212556) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085524113) (lf 936836693758312474) (lf 123709085524113) (lf 123709085524113)) (lf 3359031)) (node (node (lf 3288473613) (lf 864785693569187884) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703204) (lf 6051198663690790535176) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7181475939) (lf 828755801064947750) (lf 7181475939) (lf 7181475939)) (lf 3424627)) (node (node (lf 10404098780955983101962) (lf 1026932871938015284) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691323553) (lf 1071984263790706696) (lf 106115691323553) (lf 106115691323553)) (node (lf 909359) (lf 891817192172601406) (lf 909359) (lf 909359)) (lf 9060433972)) (node (node (lf 2617548835) (lf 900825484362317888) (lf 2617548835) (lf 2617548835)) (node (lf 1477229061188648968) (lf 936836693355659284) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 1941693) (lf 125353386082390))) (node (node (node (lf 106507) (lf 8265060165114212745244) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 7114276950) (lf 130303739076749) (lf 130303739076749)) (node (lf 14094467220) (lf 828759099197227040) (lf 14094467220) (lf 14094467220)) (lf 3342663)) (node (node (lf 1812111379) (lf 1026915279752052780) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 6493992579054663139336) (lf 105015642841239) (lf 105015642841239)) (node (lf 130307497435301) (lf 127555698212902) (lf 130307497435301) (lf 130307497435301)) (lf 3506557)) (node (node (lf 86322065875085) (lf 123152416636980) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 8781316788803793485836) (lf 5033746499) (lf 5033746499)) (node (lf 974947) (lf 130855843856494) (lf 974947) (lf 974947)) (lf 100064886997046)) (node (node (lf 3557138469) (lf 1035933474257289280) (lf 3557138469) (lf 3557138469)) (node (lf 1044949476249731208) (lf 114359142121492) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 3178761) (lf 136347495645195)))) (node (node (node (node (lf 1335431) (lf 136347495776267) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 918844282260521032) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 7231916392896497319958) (lf 112713566560397) (lf 112713566560397)) (lf 3326231)) (node (node (lf 7526974222789667537028) (lf 9150611967044938924060) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 136347495776346) (lf 12819243183) (lf 12819243183)) (node (lf 6241869901) (lf 7305703376888051138596) (lf 6241869901) (lf 6241869901)) (lf 3408225)) (node (node (lf 1286293) (lf 900819985864507444) (lf 1286293) (lf 1286293)) (node (lf 104466222497946) (lf 936845488643506184) (lf 104466222497946) (lf 104466222497946)) (node (lf 9076843046387410583718) (lf 1071984266072408106) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85771235967004)) (node (node (lf 12819095707) (lf 8486403093894271664182) (lf 12819095707) (lf 12819095707)) (node (lf 13758963909) (lf 828753600296828940) (lf 13758963909) (lf 13758963909)) (node (lf 8121147479) (lf 122059078959174) (lf 8121147479) (lf 8121147479)) (lf 1116998269764829248))) (node (node (node (lf 2483200005) (lf 1008892084880834588) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783114616842) (lf 9150593976835685220424) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13893198023) (lf 882787996242837526) (lf 13893198023) (lf 13893198023)) (lf 3195179)) (node (node (lf 1433739) (lf 819749696221659180) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 13959602264) (lf 97318457409680) (lf 97318457409680)) (node (lf 1585320401323098144) (lf 999907979933827108) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3457387)) (node (node (lf 12416458903) (lf 1116998268757737524) (lf 12416458903) (lf 12416458903)) (node (lf 12819292335) (lf 936856483759947784) (lf 12819292335) (lf 12819292335)) (node (lf 1630363545428901930) (lf 1044943977012838448) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1116987273641295883)) (node (node (lf 12953329823) (lf 100062672404534) (lf 12953329823) (lf 12953329823)) (node (lf 127007486189767) (lf 1044943974596919308) (lf 127007486189767) (lf 127007486189767)) (lf 206716307144792) (lf 112159514902604))) (node (node (node (lf 319495) (lf 8265006121918684200988) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 1117004865827717196) (lf 103915728511147) (lf 103915728511147)) (node (lf 1008921229322190992) (lf 7453250302382673575962) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3350935)) (node (node (lf 9731940489) (lf 900814489514475564) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 666607517547266056) (lf 1499191) (lf 1499191)) (node (lf 15369789603) (lf 7305703377987562766374) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 1286173) (lf 123151745466420) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 6051198665889813790732) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040902830) (lf 114362364133444) (lf 16040902830) (lf 16040902830)) (lf 125351036878859)) (node (node (lf 6644097059) (lf 8486403099391829803072) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 6494001592850987663380) (lf 128107132035271) (lf 128107132035271)) (lf 25636552766) (lf 126453166162006))) (node (node (node (lf 1155211) (lf 9150503880653881835548) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 123152416637014) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104419557713788950) (lf 909828290536620064) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3375437)) (node (node (lf 12013707411) (lf 1008900880974168108) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 738665111585325064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1062975421309026468) (lf 882796792335859750) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408255)) (node (node (lf 846764701413228692) (lf 1117018059967332404) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235326147) (lf 828747003226963980) (lf 15235326147) (lf 15235326147)) (node (lf 811059) (lf 130856783380590) (lf 811059) (lf 811059)) (lf 1035927978913873974)) (node (node (lf 6778429477) (lf 1026926274868363328) (lf 6778429477) (lf 6778429477)) (node (lf 99740291179273090748661770) (lf 122055723515924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3326217) (lf 1035951068658057312))))) (node (node (node (node (node (lf 155659) (lf 1035953267681312868) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 1008911876761583680) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263322349706) (lf 6493992586751244533782) (lf 113263322349706) (lf 113263322349706)) (lf 3162383)) (node (node (lf 42334217805837) (lf 1008892084881145884) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 126450951569494) (lf 3288719399) (lf 3288719399)) (node (lf 1549291054346977352) (lf 6494001601647080685604) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3490135)) (node (node (lf 14161240211) (lf 8412724198492798189612) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 7305658325498614562824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13208400242012121219110) (lf 114360350081062) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85771235328007)) (node (node (lf 2214846491) (lf 864791189785149494) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 828750301761896460) (lf 15235375299) (lf 15235375299)) (node (lf 2023603) (lf 127556100227134) (lf 2023603) (lf 2023603)) (lf 900825487919087680))) (node (node (node (lf 1335443) (lf 774704903854850076) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 1035937872303800392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 936861435992506508) (lf 999895884366217238) (lf 936861435992506508) (lf 936861435992506508)) (lf 3178785)) (node (node (lf 253969) (lf 864785690750517292) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 9150621011627589025888) (lf 12819226791) (lf 12819226791)) (node (lf 15034212558) (lf 1044931881579446308) (lf 15034212558) (lf 15034212558)) (lf 3391845)) (node (node (lf 10256777031044682629126) (lf 1026920777309929524) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548445) (lf 882806691161735176) (lf 1548445) (lf 1548445)) (node (lf 136904835915977) (lf 114361558761520) (lf 136904835915977) (lf 136904835915977)) (lf 819749693805658123)) (node (node (lf 1318945) (lf 8412634131997808754742) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 7453277316283856453644) (lf 15369609413) (lf 15369609413)) (node (lf 7986798679) (lf 122059347394634) (lf 7986798679) (lf 7986798679)) (lf 109957203165195))) (node (node (node (lf 11074084997) (lf 7527091322972686172188) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1117002666804592712) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1071971070590697494) (lf 16040845519) (lf 16040845519)) (lf 3457325)) (node (node (lf 1433759) (lf 9150404810258172526636) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 130857453920366) (lf 3691421747) (lf 3691421747)) (node (lf 140752589668560) (lf 127557308809252) (lf 140752589668560) (lf 140752589668560)) (lf 3408241)) (node (node (lf 12416458889) (lf 1026930672914726964) (lf 12416458889) (lf 12416458889)) (node (lf 175926223028272) (lf 1044943974328483848) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307430383788) (lf 127557308907568) (lf 130307430383788) (lf 130307430383788)) (lf 105562444922932)) (node (node (lf 106113677893777) (lf 9150593966940080570422) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 936831195797438484) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153058410315186360) (lf 112157300195339))) (node (node (node (lf 1630343) (lf 8265042150715703230492) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 1026932872340865100) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107586627) (lf 6493992592248802672672) (lf 6107586627) (lf 6107586627)) (lf 3506497)) (node (node (lf 11879456905) (lf 918828888023990316) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 828744803935240200) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1603345245797105700) (lf 855785095410728998) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3187075)) (node (node (lf 51129505521685) (lf 123151745499188) (lf 51129505521685) (lf 51129505521685)) (node (lf 9445602264933595545760) (lf 7010429357724455305228) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 24696963120) (lf 122059079745606) (lf 24696963120) (lf 24696963120)) (lf 136348770959412)) (node (node (lf 11476983971) (lf 8265060184905422045248) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 1044931880505704468) (lf 128106595131529) (lf 128106595131529)) (lf 141303889002688) (lf 123154631229530)))) (node (node (node (node (lf 1106053) (lf 1117018059967332363) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 1035933474525855808) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132458639373) (lf 6494001593950499291158) (lf 51132458639373) (lf 51132458639373)) (lf 3195157)) (node (node (lf 95118293082253) (lf 1116978477548650524) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 1035951066443415642) (lf 4228243499) (lf 4228243499)) (node (lf 50033349713947) (lf 747687704002871332) (lf 50033349713947) (lf 50033349713947)) (lf 3342681)) (node (node (lf 29139004465157) (lf 8486529189186280128556) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711688377) (lf 1044926382142177288) (lf 16711688377) (lf 16711688377)) (node (lf 131407277777063) (lf 122056931475494) (lf 131407277777063) (lf 131407277777063)) (lf 85770967367708)) (node (node (lf 4228112411) (lf 864791191127326774) (lf 4228112411) (lf 4228112411)) (node (lf 11953940561512800755778) (lf 6493992581253686394892) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 135255098540210) (lf 122059750932548) (lf 135255098540210) (lf 135255098540210)) (lf 105562445135936))) (node (node (node (lf 872488965) (lf 9150359765465805717532) (lf 872488965) (lf 872488965)) (node (lf 3288653833) (lf 1026930672914874440) (lf 3288653833) (lf 3288653833)) (node (lf 5302214727) (lf 891813891356016662) (lf 5302214727) (lf 5302214727)) (lf 3162407)) (node (node (lf 81605370723245044590002182) (lf 94564040212524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 1117018059967381604) (lf 4362477613) (lf 4362477613)) (node (lf 123160269275294) (lf 101166076330020) (lf 123160269275294) (lf 123160269275294)) (lf 3359079)) (node (node (lf 12282159251) (lf 918839882200645684) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 101164197281800) (lf 1564735) (lf 1564735)) (node (lf 128108541542600) (lf 1071957878195994672) (lf 128108541542600) (lf 128108541542600)) (lf 94567060389932)) (node (node (lf 53330676293649) (lf 1026920777310191670) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412634141899923931268) (lf 8781442889593360089100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712130743) (lf 15570960472) (lf 16712130743) (lf 16712130743)) (lf 1035937874518523976))) (node (node (node (lf 13221601413) (lf 8412535038512355262492) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1035940071327055948) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 1071984264730230806) (lf 123709085556937) (lf 123709085556937)) (lf 3424565)) (node (node (lf 1187857) (lf 8265006130714777223212) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 936825697433911304) (lf 12282388627) (lf 12282388627)) (node (lf 140752589553824) (lf 127558248333348) (lf 140752589553824) (lf 140752589553824)) (lf 3539313)) (node (node (lf 101165808402568) (lf 112155958018100) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115691421881) (lf 122054918209544) (lf 106115691421881) (lf 106115691421881)) (node (lf 909415) (lf 1071953475720118320) (lf 909415) (lf 909415)) (lf 112155286732811)) (node (node (lf 15101075617) (lf 9150620988537844842550) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964745) (lf 936833394820726804) (lf 48933166964745) (lf 48933166964745)) (lf 25502318684) (lf 6040502283))) (node (node (node (lf 13490069641) (lf 9150485866255372320796) (lf 13490069641) (lf 13490069641)) (node (lf 103915728511117) (lf 123151745499222) (lf 103915728511117) (lf 103915728511117)) (node (lf 1720516) (lf 828753601639006240) (lf 1720516) (lf 1720516)) (lf 3227973)) (node (node (lf 14027202705) (lf 9150503889449974857772) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 936833394015420424) (lf 105015777091735) (lf 105015777091735)) (node (lf 130307766132933) (lf 114361558679590) (lf 130307766132933) (lf 130307766132933)) (lf 3416479)) (node (node (lf 10478164980977407000588) (lf 136347495645236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 666609716570521612) (lf 1597507) (lf 1597507)) (node (lf 974965) (lf 13960151128) (lf 974965) (lf 974965)) (lf 900819990360948790)) (node (node (lf 15235113123) (lf 105559156768832) (lf 15235113123) (lf 15235113123)) (node (lf 8560226109437932765320) (lf 999907978860085268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3449251) (lf 7114276875)))) (node (node (node (node (lf 1597573) (lf 1117019160754192486) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 918844281186779208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495245658989821964) (lf 999890386807996438) (lf 1495245658989821964) (lf 1495245658989821964)) (lf 3227927)) (node (node (lf 112711552835717) (lf 9150593952646429409308) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 1117018059967332442) (lf 7449600047) (lf 7449600047)) (node (lf 12765561280206010400794) (lf 828759099465662500) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3473755)) (node (node (lf 1220755) (lf 9150620983040286703660) (lf 1220755) (lf 1220755)) (node (lf 12013887643) (lf 7010555456314998652936) (lf 12013887643) (lf 12013887643)) (node (lf 9076870068535266394310) (lf 122058140106794) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1026906486276390940)) (node (node (lf 12819112095) (lf 900819987072614454) (lf 12819112095) (lf 12819112095)) (node (lf 13758931139) (lf 738667310608580620) (lf 13758931139) (lf 13758931139)) (node (lf 2023543) (lf 114362497564742) (lf 2023543) (lf 2023543)) (lf 1035933476472012864))) (node (node (node (lf 1409392645) (lf 918820090991247388) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8412724213885960978504) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 936853186164539414) (lf 14027448519) (lf 14027448519)) (lf 3408169)) (node (node (lf 1433745) (lf 1116987273641361452) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1071946879120293924) (lf 106114751766673) (lf 106114751766673)) (node (lf 1585320401323098144) (lf 8781532974780047196196) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3359083)) (node (node (lf 10805764245) (lf 1026926274868150324) (lf 10805764245) (lf 10805764245)) (node (lf 12953575607) (lf 936853185225015304) (lf 12953575607) (lf 12953575607)) (node (lf 61030076604459) (lf 936857585955946544) (lf 61030076604459) (lf 61030076604459)) (lf 1035922481355735084)) (node (node (lf 10805829789) (lf 1008906378532306998) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 127555697999884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1693419988264583256) (lf 130857453863000) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 112159246434380))) (node (node (node (lf 1105927) (lf 7527136358968959959068) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 1026932871938129996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322191048) (lf 6493992588950267789338) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3408183)) (node (node (lf 2214731785) (lf 9150449846254446313516) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703188) (lf 6124985639985762959368) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7181492323) (lf 936842192121839654) (lf 7181492323) (lf 7181492323)) (lf 3252619)) (node (node (lf 10671595675) (lf 112157300195380) (lf 10671595675) (lf 10671595675)) (node (lf 141300197744817) (lf 5534689831825006821388) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449960551) (lf 104465953390654) (lf 7449960551) (lf 7449960551)) (lf 6040223755)) (node (node (lf 2885984291) (lf 900825484630753344) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 6125057704176870785044) (lf 114912455614661) (lf 114912455614661)) (lf 17181802684) (lf 125351037157387))) (node (node (node (lf 221195) (lf 8412634117704157593628) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 136347495645270) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1605780) (lf 936845490254118944) (lf 1605780) (lf 1605780)) (lf 3457353)) (node (node (lf 1812127763) (lf 1035922479141011500) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 828752500516749320) (lf 100617327796375) (lf 100617327796375)) (node (lf 1062977070778040516) (lf 1071957877524906022) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3539325)) (node (node (lf 88521223348365) (lf 1117015860944044084) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 6124994649384040972300) (lf 13356277955) (lf 13356277955)) (node (lf 974931) (lf 14899675224) (lf 974931) (lf 974931)) (lf 1008906381149601846)) (node (node (lf 3020201989) (lf 105560230510656) (lf 3020201989) (lf 3020201989)) (node (lf 1663051) (lf 122059750539284) (lf 1663051) (lf 1663051)) (lf 3211529) (lf 136348770959450)))) (node (node (node (node (lf 1597575) (lf 136348770959466) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 9150503904843137646664) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 7305703369191469744150) (lf 130306155323589) (lf 130306155323589)) (lf 3244315)) (node (node (lf 7527046280383705464964) (lf 1035913683316555804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 8486529217773582450784) (lf 16040468655) (lf 16040468655)) (node (lf 6241869853) (lf 7453277329477995986980) (lf 6241869853) (lf 6241869853)) (lf 3440993)) (node (node (lf 1220741) (lf 918834384642424884) (lf 1220741) (lf 1220741)) (node (lf 103366039781530) (lf 792708307113869320) (lf 103366039781530) (lf 103366039781530)) (node (lf 9076870068535266164902) (lf 855785096081817648) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1116978478555529244)) (node (node (lf 14966579355) (lf 900819988146356278) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 7453232280287582666764) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121147447) (lf 127556637098054) (lf 8121147447) (lf 8121147447)) (lf 918844284206678088))) (node (node (node (lf 4630683653) (lf 1026906483658752028) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 8486529204579442917448) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 999907978994302998) (lf 14966972619) (lf 14966972619)) (lf 3326251)) (node (node (lf 1695883) (lf 8264961094718503436332) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 14899871861) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 141302345490641) (lf 1044943976207532068) (lf 141302345490641) (lf 141302345490641)) (lf 3506539)) (node (node (lf 12416376969) (lf 918844280247222324) (lf 12416376969) (lf 12416376969)) (node (lf 12819292319) (lf 999906878543134728) (lf 12819292319) (lf 12819292319)) (node (lf 1630361895557480490) (lf 8781541988576371720240) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116987274916986924)) (node (node (lf 15100813471) (lf 1116992771199811638) (lf 15100813471) (lf 15100813471)) (node (lf 927851487757353094) (lf 999910177346502668) (lf 927851487757353094) (lf 927851487757353094)) (lf 141303956299961) (lf 1008918473160097803))) (node (node (node (lf 581639) (lf 8412580074508629049372) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8412724216084984234060) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 114361558581274) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3375425)) (node (node (lf 10805715085) (lf 8486403088396713525292) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680279) (lf 999880490263674888) (lf 34638307680279) (lf 34638307680279)) (node (lf 15504007363) (lf 936845490656772134) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 18143888236565) (lf 125351037157428) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 6124985642184786214924) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040706222) (lf 107764488273988) (lf 16040706222) (lf 16040706222)) (lf 126452897726516)) (node (node (lf 11208532131) (lf 900825485704495168) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 828753600833699860) (lf 114912455614601) (lf 114912455614601)) (lf 25636487230) (lf 7114244107))) (node (node (node (lf 1269899) (lf 85767947468828) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 1117015860944044118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348809) (lf 122058140024864) (lf 53332287348809) (lf 53332287348809)) (lf 3391821)) (node (node (lf 14161191059) (lf 1026915279752085548) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 999889286356828168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1062977070777794724) (lf 936857585284857894) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3441023)) (node (node (lf 846764701413228684) (lf 126450951569460) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13624729795) (lf 7453178237092054122508) (lf 13624729795) (lf 13624729795)) (node (lf 679987) (lf 130857454469230) (lf 679987) (lf 679987)) (lf 100064618692662)) (node (node (lf 6778298373) (lf 1035933474257322048) (lf 6778298373) (lf 6778298373)) (node (lf 927853687049044106) (lf 828750302432985110) (lf 927853687049044106) (lf 927853687049044106)) (lf 3178765) (lf 123154362876000))))) (node (node (node (node (node (lf 548883) (lf 125351439925259) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 9150593972437638709312) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 7305649325995941199894) (lf 1679437) (lf 1679437)) (lf 3211535)) (node (node (lf 80999653353768227677749252) (lf 1026906483659063324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1117019159478976598) (lf 4228259887) (lf 4228259887)) (node (lf 1549304248486510664) (lf 828753601907441700) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3178841)) (node (node (lf 7748434236364146507923) (lf 8486511174787770613804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 936839991085285384) (lf 12953526455) (lf 12953526455)) (node (lf 13208400242012120989734) (lf 122059750686758) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 85770967089180)) (node (node (lf 2214846487) (lf 864791190053584950) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 7453205258689818394636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859795) (lf 936857587298123844) (lf 1859795) (lf 1859795)) (lf 918839882200645643))) (node (node (node (lf 1597587) (lf 8264916049926136627228) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 109958277021768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062963875027697804) (lf 1044931880639922198) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3244321)) (node (node (lf 647185) (lf 900814488306352172) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 1117015860944126048) (lf 16040452263) (lf 16040452263)) (node (lf 123160269275294) (lf 8781442902787499622436) (lf 123160269275294) (lf 123160269275294)) (lf 3424613)) (node (node (lf 10256777044238822162438) (lf 1035927976698888244) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 891813890416492552) (lf 12953559213) (lf 12953559213)) (node (lf 136904835899593) (lf 101166881636400) (lf 136904835899593) (lf 136904835899593)) (lf 864785690750451723)) (node (node (lf 53328528793629) (lf 9150503894947532996662) (lf 53328528793629) (lf 53328528793629)) (node (lf 13758931077) (lf 936845488911941644) (lf 13758931077) (lf 13758931077)) (node (lf 7986798647) (lf 1071978770661752906) (lf 7986798647) (lf 7986798647)) (lf 1008916277022687304))) (node (node (node (lf 13221568645) (lf 819740899860201500) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 112156226535500) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 122055857733654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3522861)) (node (node (lf 1695903) (lf 7379562415175108132908) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 5460866824533992112136) (lf 3557187603) (lf 3557187603)) (node (lf 123709957996704) (lf 1071971071530221604) (lf 123709957996704) (lf 123709957996704)) (lf 3441009)) (node (node (lf 87970997764232) (lf 1035937872303685684) (lf 87970997764232) (lf 87970997764232)) (node (lf 175926223028256) (lf 114358336815112) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 1071971072335527984) (lf 1957999) (lf 1957999)) (lf 109960223064116)) (node (node (lf 123705863938193) (lf 1026920777712959542) (lf 123705863938193) (lf 123705863938193)) (node (lf 1646665) (lf 999881590580625428) (lf 1646665) (lf 1646665)) (lf 140754200477880) (lf 1117004866834595916))) (node (node (node (lf 1122313) (lf 8412616103305648078876) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 9150611993433217990732) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 7305649331493499338784) (lf 1728707) (lf 1728707)) (lf 3522881)) (node (node (lf 14026940553) (lf 8265060173910305767468) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 936831194992132104) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13134604253569890156580) (lf 882806693175001126) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3219847)) (node (node (lf 51129505521677) (lf 125351037190196) (lf 51129505521677) (lf 51129505521677)) (node (lf 9445602264933595480224) (lf 7231790286609372577804) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 24696963120) (lf 127556637884486) (lf 24696963120) (lf 24696963120)) (lf 864791193073483830)) (node (node (lf 12013854883) (lf 8412634137495366893632) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035209) (lf 114361558532116) (lf 128107132035209) (lf 128107132035209)) (lf 3195139) (lf 125351037190155)))) (node (node (node (node (lf 1138821) (lf 1117018061242564708) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9150620994035402981440) (lf 1368103) (lf 1368103)) (node (lf 1495245658989871172) (lf 828753600967917590) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 3227925)) (node (node (lf 112710479126669) (lf 8412724189696705167388) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 123152416637018) (lf 7449468971) (lf 7449468971)) (node (lf 1558296054712647754) (lf 1044926384021225508) (lf 1558296054712647754) (lf 1558296054712647754)) (lf 3359067)) (node (node (lf 10182836931262867980292) (lf 1026915280154820652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136352328261814) (lf 828755799051681800) (lf 136352328261814) (lf 136352328261814)) (node (lf 135805324288167) (lf 127554489614374) (lf 135805324288167) (lf 135805324288167)) (lf 85767678558219)) (node (node (lf 4228112407) (lf 9150449851752004452406) (lf 4228112407) (lf 4228112407)) (node (lf 11953832472922519257092) (lf 7305649320498383061004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 991349) (lf 127557309071428) (lf 991349) (lf 991349)) (lf 1008911876090232843))) (node (node (node (lf 1409359877) (lf 819740897712701468) (lf 1409359877) (lf 1409359877)) (node (lf 3288637449) (lf 1035937872303833160) (lf 3288637449) (lf 3288637449)) (node (lf 7449731147) (lf 114361558548502) (lf 7449731147) (lf 7449731147)) (lf 3211559)) (node (node (lf 1187979) (lf 1008900880973856812) (lf 1187979) (lf 1187979)) (node (lf 401453) (lf 1117019159479009382) (lf 401453) (lf 401453)) (node (lf 14966964382) (lf 122058140057636) (lf 14966964382) (lf 14966964382)) (lf 3408231)) (node (node (lf 12282224791) (lf 105558888153140) (lf 12282224791) (lf 12282224791)) (node (lf 4362592311) (lf 122058139828232) (lf 4362592311) (lf 4362592311)) (node (lf 136355080093896) (lf 1044939578966261808) (lf 136355080093896) (lf 136355080093896)) (lf 94564040146955)) (node (node (lf 10625612834976808796176) (lf 1035927976699150390) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47833655337027) (lf 909828289194442764) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577781943) (lf 15571075280) (lf 16577781943) (lf 16577781943)) (lf 109960223342664))) (node (node (node (lf 11074183301) (lf 819740901202378780) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 112157300277324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724066449) (lf 6051252716781923729434) (lf 114912724066449) (lf 114912724066449)) (lf 3473717)) (node (node (lf 1140957193) (lf 8412580083304722071596) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 5534689829625983565832) (lf 1466531) (lf 1466531)) (node (lf 1859683) (lf 1071978768111616036) (lf 1859683) (lf 1859683)) (lf 3359091)) (node (node (lf 101165808386184) (lf 112156226453556) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115691421873) (lf 127552476348424) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449927759) (lf 1071978768916922416) (lf 7449927759) (lf 7449927759)) (lf 9060401204)) (node (node (lf 8265006124671624773776) (lf 1116992771199942710) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166948361) (lf 6051252713483388846100) (lf 48933166948361) (lf 48933166948361)) (lf 2105581) (lf 123154362794070))) (node (node (node (lf 900799099506311300) (lf 918820091662532636) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 125351037190230) (lf 130304007577741) (lf 130304007577741)) (node (lf 1720468) (lf 936839992695898144) (lf 1720468) (lf 1720468)) (lf 3162439)) (node (node (lf 7674638256168252833928) (lf 94564040491052) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 936836692550352904) (lf 101717107859607) (lf 101717107859607)) (node (lf 130307766132901) (lf 101166210547750) (lf 130307766132901) (lf 130307766132901)) (lf 3441021)) (node (node (lf 88521223397525) (lf 1026943867054456884) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 999880490532110348) (lf 4765294659) (lf 4765294659)) (node (lf 958563) (lf 14899871928) (lf 958563) (lf 958563)) (lf 918834388602028086)) (node (node (lf 8338730055520019054755) (lf 1008911876090413120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044945627757707400) (lf 1044943975133790228) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3482023) (lf 9329000538)))) (node (node (node (node (lf 1138823) (lf 136347495776263) (lf 1138823) (lf 1138823)) (node (lf 100617059360931) (lf 8265060189303468556360) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082885) (lf 936842191048097814) (lf 114912724082885) (lf 114912724082885)) (lf 3277079)) (node (node (lf 112711552966797) (lf 8486529180390187106332) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 126450951569498) (lf 11879702699) (lf 11879702699)) (node (lf 1558295504352788506) (lf 7010555471708161441828) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490139)) (node (node (lf 10537312403) (lf 1116987273641803820) (lf 10537312403) (lf 10537312403)) (node (lf 104466222563498) (lf 7231916385199915925512) (lf 104466222563498) (lf 104466222563498)) (node (lf 9076870068535266394278) (lf 127555698245674) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1035913685262712860)) (node (node (lf 14966595743) (lf 8265042165009354391606) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 1044925282898968588) (lf 125907840311491) (lf 125907840311491)) (node (lf 991351) (lf 122059750948934) (lf 991351) (lf 991351)) (lf 105562176831552))) (node (node (node (lf 2483134469) (lf 85767678754844) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 8486511190180933402696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966989007) (lf 999903580947726358) (lf 14966989007) (lf 14966989007)) (lf 3457321)) (node (node (lf 1695889) (lf 7379517379178834346028) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 122057602801712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 193520556802080) (lf 936857585150640164) (lf 193520556802080) (lf 193520556802080)) (lf 3391851)) (node (node (lf 10134659209) (lf 1035933474257109044) (lf 10134659209) (lf 10134659209)) (node (lf 12953575599) (lf 999903580008202248) (lf 12953575599) (lf 12953575599)) (node (lf 1630363545429098570) (lf 891809489148756016) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94565113888779)) (node (node (lf 106113677910173) (lf 1026920777310224438) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768226848774) (lf 7453340366678639755276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 206716307161204) (lf 112155958018059))) (node (node (node (lf 73735) (lf 864776896133988380) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 1035940071327088716) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8265082710607389065360) (lf 936838892781600794) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3424567)) (node (node (lf 3288473609) (lf 7527172396562072010796) (lf 3288473609) (lf 3288473609)) (node (lf 11363716796102272647188) (lf 6493920521460625080328) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15504023779) (lf 828759099599880230) (lf 15504023779) (lf 15504023779)) (lf 3375481)) (node (node (lf 10537361555) (lf 1117004865827602484) (lf 10537361555) (lf 10537361555)) (node (lf 141300197744801) (lf 5682263784414951669772) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449927759) (lf 122058542874686) (lf 7449927759) (lf 7449927759)) (lf 9328869428)) (node (node (lf 2886000675) (lf 8265042170506912530496) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 6493992585651732906004) (lf 128106595147973) (lf 128106595147973)) (lf 25636552814) (lf 126452897726550))) (node (node (node (lf 352267) (lf 8486421093999130017820) (lf 352267) (lf 352267)) (node (lf 8707709976289488486564) (lf 1026943867054456918) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106488855) (lf 1044931881311010848) (lf 48934106488855) (lf 48934106488855)) (lf 3244363)) (node (node (lf 10134659219) (lf 94565114232876) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 7305649318299359805448) (lf 105015642742935) (lf 105015642742935)) (node (lf 1062977070778040484) (lf 999903582021468198) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359103)) (node (node (lf 103914654638221) (lf 1035953265466703924) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 6272568601973985820684) (lf 13624713411) (lf 13624713411)) (node (lf 974899) (lf 15570763864) (lf 974899) (lf 974899)) (lf 1008906378532012043)) (node (node (lf 6778363941) (lf 1116998268757917760) (lf 6778363941) (lf 6778363941)) (node (lf 58829979623499) (lf 127557308678164) (lf 58829979623499) (lf 58829979623499)) (lf 3227913) (lf 1026943869403299936)))) (node (node (node (node (lf 1204363) (lf 774704901304713244) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 109957203279944) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 7453277321781414592534) (lf 114912724033677) (lf 114912724033677)) (lf 3375389)) (node (node (lf 7527046286980976582794) (lf 9150620974244193681436) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 1026943867457142880) (lf 11745452199) (lf 11745452199)) (node (lf 6510321741) (lf 936845490522554404) (lf 6510321741) (lf 6510321741)) (lf 3490145)) (node (node (lf 10537312389) (lf 100061329932340) (lf 10537312389) (lf 10537312389)) (node (lf 104465551409306) (lf 999895883426693128) (lf 104465551409306) (lf 104465551409306)) (node (lf 9076870067985174806694) (lf 882806693846089776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1116978477548142603)) (node (node (lf 12819095703) (lf 9150485880549023481910) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 828755799320117260) (lf 112713432342661) (lf 112713432342661)) (node (lf 974951) (lf 1071978770393317446) (lf 974951) (lf 974951)) (lf 109960223178824))) (node (node (node (lf 4630814725) (lf 85769020932124) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 1026930673317609544) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 1044943975268007958) (lf 16040714443) (lf 16040714443)) (lf 3375405)) (node (node (lf 1302663) (lf 8412535047308448284716) (lf 1302663) (lf 1302663)) (node (lf 105564995960976) (lf 15570960501) (lf 105564995960976) (lf 105564995960976)) (node (lf 123710025113761) (lf 909817290588504100) (lf 123710025113761) (lf 123710025113761)) (lf 3539307)) (node (node (lf 10805747849) (lf 109956934729780) (lf 10805747849) (lf 10805747849)) (node (lf 864796144030826654) (lf 1044942874816839688) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906676941) (lf 936859784979234864) (lf 15906676941) (lf 15906676941)) (lf 100064618266676)) (node (node (lf 10805813393) (lf 8412724203990356328502) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 122055186645004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905775456441) (lf 1008918476045942860))) (node (node (node (lf 1122439) (lf 7527172387765978988572) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 8486511192379956658252) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229187940496) (lf 122058139975706) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3408193)) (node (node (lf 11879456909) (lf 900814490588217388) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 6051207670890045292552) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504007331) (lf 792724799788285990) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 18143888236557) (lf 126450683002932) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 6272559594774731063308) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407076245678) (lf 127556503666756) (lf 131407076245678) (lf 131407076245678)) (lf 7113965579)) (node (node (lf 11476967587) (lf 9150485886046581620800) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 936839991890591764) (lf 128106595147913) (lf 128106595147913)) (lf 17249018081) (lf 136348502523990))) (node (node (node (lf 1400971) (lf 1035913683047989276) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 1035953265466703958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769431) (lf 936853186835628064) (lf 66526963769431) (lf 66526963769431)) (lf 3457357)) (node (node (lf 10403111059) (lf 1035922479141044268) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1044925282630533128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 891803991590617126) (lf 1892455) (lf 1892455)) (lf 3473791)) (node (node (lf 846763051944411276) (lf 1117019159478976564) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161600707) (lf 936833394283855884) (lf 14161600707) (lf 14161600707)) (node (lf 13651122103079349665842) (lf 1044943977952362558) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1116992772206690358)) (node (node (lf 55528894341157) (lf 105560230543424) (lf 55528894341157) (lf 55528894341157)) (node (lf 927853687049044106) (lf 936836693489877014) (lf 927853687049044106) (lf 927853687049044106)) (lf 3195149) (lf 123152416636939))))) (node (node (node (node (node (lf 548899) (lf 125353654567012) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 1026926275271098432) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 936838892513165334) (lf 42336231399437) (lf 42336231399437)) (lf 3244303)) (node (node (lf 81000833945388945089052676) (lf 1035913683048022044) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 136347495776342) (lf 7449485359) (lf 7449485359)) (node (lf 1549304248956297288) (lf 7305658340891777351716) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3277145)) (node (node (lf 1220629) (lf 1008900881645305900) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 747672310840082440) (lf 136902151184567) (lf 136902151184567)) (node (lf 128108608643239) (lf 127557308825638) (lf 128108608643239) (lf 128108608643239)) (lf 819740903148535836)) (node (node (lf 4228128799) (lf 8265006136212335362102) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 936836692818788364) (lf 1613893) (lf 1613893)) (node (lf 1859763) (lf 1044943978355015748) (lf 1859763) (lf 1859763)) (lf 105562176667712))) (node (node (node (lf 1597603) (lf 8412490002516081475612) (lf 1597603) (lf 1597603)) (node (lf 3288653861) (lf 1117002666804428872) (lf 3288653861) (lf 3288653861)) (node (lf 1062962225558880396) (lf 8781442895090918227990) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3277089)) (node (node (lf 253963) (lf 918828887084269612) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 1035953265735155812) (lf 16040583343) (lf 16040583343)) (node (lf 15034212510) (lf 891813892295540772) (lf 15034212510) (lf 15034212510)) (lf 3457381)) (node (node (lf 10256777044239291965446) (lf 100062672109620) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559197) (lf 909828288926007304) (lf 12953559197) (lf 12953559197)) (node (lf 1117020816129425608) (lf 122058140155952) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 900814492534374444)) (node (node (lf 53328528777233) (lf 100061598629942) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 999895883695128588) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986667575) (lf 1071984268219891786) (lf 7986667575) (lf 7986667575)) (lf 1026930675263766600))) (node (node (node (lf 10000375941) (lf 819740900128636956) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1008918473160179788) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858317001) (lf 127558248218646) (lf 114912858317001) (lf 114912858317001)) (lf 3375413)) (node (node (lf 1695919) (lf 864785692227010604) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 6493884492663606050824) (lf 1499315) (lf 1499315)) (node (lf 140752589668512) (lf 122056797257764) (lf 140752589668512) (lf 140752589668512)) (lf 3457393)) (node (node (lf 101165808402580) (lf 109958276907060) (lf 101165808402580) (lf 101165808402580)) (node (lf 1441187619047604256) (lf 122059750440968) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449960551) (lf 122057602564144) (lf 7449960551) (lf 7449960551)) (lf 109955995041803)) (node (node (lf 123708011454621) (lf 9150611981338590085174) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964805) (lf 6051225691885624573972) (lf 48933166964805) (lf 48933166964805)) (lf 136905708339384) (lf 1117004867103031372))) (node (node (node (lf 9740205138888510980100) (lf 8486403079600620503068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 9150621000632472748108) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 936838893184253984) (lf 1728659) (lf 1728659)) (lf 3547567)) (node (node (lf 11879587985) (lf 8412634126500250615852) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 999881589775319048) (lf 101717107957927) (lf 101717107957927)) (node (lf 1603345245796859940) (lf 891813892429758502) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3375485)) (node (node (lf 51129237020685) (lf 126450683035700) (lf 51129237020685) (lf 51129237020685)) (node (lf 9445602264933327044768) (lf 7305577262904345001996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 24696963120) (lf 122059348181066) (lf 24696963120) (lf 24696963120)) (lf 864791188308672523)) (node (node (lf 15235080355) (lf 918839884214009920) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747652) (lf 936856484565254164) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 3285391) (lf 125353654517850)))) (node (node (node (node (lf 1204357) (lf 126450951569419) (lf 1204357) (lf 1204357)) (node (lf 6912663591) (lf 1116998268758081600) (lf 6912663591) (lf 6912663591)) (node (lf 1495245658989871116) (lf 936839992024809494) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 3162391)) (node (node (lf 95118293049477) (lf 8486511165991677591580) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1117015860944044122) (lf 4228243495) (lf 4228243495)) (node (lf 1558296054712647706) (lf 936842191987621924) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 3391835)) (node (node (lf 1243008891726479364) (lf 9150611975841031946284) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12819259547) (lf 7453250292487068925960) (lf 12819259547) (lf 12819259547)) (node (lf 128108608413863) (lf 828759099868315690) (lf 128108608413863) (lf 128108608413863)) (lf 85767946993675)) (node (node (lf 10805829787) (lf 7527172402059630149686) (lf 10805829787) (lf 10805829787)) (node (lf 11953940559313576148996) (lf 7453223273088327909388) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 958565) (lf 127556502880324) (lf 958565) (lf 958565)) (lf 1026926277217255488))) (node (node (node (lf 2483101701) (lf 864776894657495068) (lf 2483101701) (lf 2483101701)) (node (lf 162730942447652) (lf 109958277054536) (lf 162730942447652) (lf 162730942447652)) (node (lf 7449731143) (lf 122058139942934) (lf 7449731143) (lf 7449731143)) (lf 3260711)) (node (node (lf 1187975) (lf 1026915279751774252) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 122056529059872) (lf 4362477613) (lf 4362477613)) (node (lf 1843297) (lf 127555698196516) (lf 1843297) (lf 1843297)) (lf 3424615)) (node (node (lf 100615985488019) (lf 105559156588596) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 127555697967112) (lf 4228309039) (lf 4228309039)) (node (lf 136355080077512) (lf 7305793455477668479024) (lf 136355080077512) (lf 136355080077512)) (lf 1008900880973791243)) (node (node (lf 10625756950164884652048) (lf 100062672371766) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687899719) (lf 114361558466572) (lf 56630687899719) (lf 56630687899719)) (node (lf 136356019617974) (lf 130857454665838) (lf 136356019617974) (lf 136356019617974)) (lf 1117002667811340360))) (node (node (node (lf 13221666949) (lf 9150404801462079504412) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 1117004865827684428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709085556881) (lf 828750302701420570) (lf 123709085556881) (lf 123709085556881)) (lf 3522869)) (node (node (lf 2214731789) (lf 8486367059599694495788) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 5903624711100845686792) (lf 1466515) (lf 1466515)) (node (lf 6913040483) (lf 1071984265669754916) (lf 6913040483) (lf 6913040483)) (lf 3391859)) (node (node (lf 1269787) (lf 1008918473160097844) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 127558248103944) (lf 106115691389105) (lf 106115691389105)) (node (lf 909391) (lf 1071984266475061296) (lf 909391) (lf 909391)) (lf 5771788299)) (node (node (lf 1335331) (lf 7527172407557188288576) (lf 1335331) (lf 1335331)) (node (lf 1477229061188665412) (lf 828750302298767380) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 2105533) (lf 123151745466379))) (node (node (node (lf 1138699) (lf 918820091930968092) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 126450683035734) (lf 103915460010125) (lf 103915460010125)) (node (lf 14094467220) (lf 7453250305681208459296) (lf 14094467220) (lf 14094467220)) (lf 3260743)) (node (node (lf 1543675923) (lf 1008900880974135340) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1044923083607244808) (lf 135802102669479) (lf 135802102669479)) (node (lf 128108474179749) (lf 122058140074022) (lf 128108474179749) (lf 128108474179749)) (lf 3473789)) (node (node (lf 88521223397517) (lf 1035951066443415604) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1044916486805815308) (lf 5033730115) (lf 5033730115)) (node (lf 958547) (lf 15570960568) (lf 958547) (lf 958547)) (lf 100064618528822)) (node (node (lf 1351717) (lf 1026926274868330560) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747592) (lf 936859783100186644) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3383707) (lf 136348502523994)))) (node (node (node (node (lf 1204359) (lf 136348502524010) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 8486421118188385828936) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 828759098526138390) (lf 114912724082829) (lf 114912724082829)) (lf 3293463)) (node (node (lf 6346382602072256233604) (lf 1026906484061798428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1117019159478976602) (lf 11879702695) (lf 11879702695)) (node (lf 6510321755) (lf 7231916400593078714404) (lf 6510321755) (lf 6510321755)) (lf 3318163)) (node (node (lf 10537312389) (lf 864791188308672564) (lf 10537312389) (lf 10537312389)) (node (lf 104466222563482) (lf 7305703361494888349704) (lf 104466222563482) (lf 104466222563482)) (node (lf 8781695141208057757862) (lf 7453367404769078444074) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85769020735499)) (node (node (lf 10671579287) (lf 8412616117599299239990) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 8781388846397831544844) (lf 15369543875) (lf 15369543875)) (node (lf 8121147495) (lf 127557309087814) (lf 8121147495) (lf 8121147495)) (lf 105560230330379))) (node (node (node (lf 4630618117) (lf 85767947190300) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1008916274808094792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 1044939577221431318) (lf 16040730831) (lf 16040730831)) (lf 3162411)) (node (node (lf 1302667) (lf 819749695953223724) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 1071953476190060592) (lf 105564995961004) (lf 105564995961004)) (node (lf 193520556769312) (lf 891802892078989348) (lf 193520556769312) (lf 193520556769312)) (lf 3441003)) (node (node (lf 12416376981) (lf 105560230330420) (lf 12416376981) (lf 12416376981)) (node (lf 106115691372703) (lf 1044939576281907208) (lf 106115691372703) (lf 106115691372703)) (node (lf 1630363545429098538) (lf 999907980739133488) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116987274648551468)) (node (node (lf 123705863954589) (lf 1035927976699183158) (lf 123705863954589) (lf 123705863954589)) (node (lf 113812943986883) (lf 1044939576550342668) (lf 113812943986883) (lf 113812943986883)) (lf 1693419988264583256) (lf 112156226453515))) (node (node (node (lf 188423) (lf 864776896402423836) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 112157300310092) (lf 97318390292645) (lf 97318390292645)) (node (lf 941365585509941392) (lf 828753601236353050) (lf 941365585509941392) (lf 941365585509941392)) (lf 3309887)) (node (node (lf 3288604689) (lf 900814489246040108) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461588500) (lf 936830095480487944) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15369789635) (lf 7231916401692590342182) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 711654513434574986) (lf 6040502324) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115557171377) (lf 5903624713299868942348) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040902862) (lf 891820490707484740) (lf 16040902862) (lf 16040902862)) (lf 125353386082356)) (node (node (lf 3422871587) (lf 8412616123096857378880) (lf 3422871587) (lf 3422871587)) (node (lf 110514274869385) (lf 936838892378947604) (lf 110514274869385) (lf 110514274869385)) (lf 210014640652350) (lf 126450683002891))) (node (node (node (lf 614411) (lf 918820093004709916) (lf 614411) (lf 614411)) (node (lf 8707655931444491223180) (lf 1035951066443415638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 47834326425623) (lf 855785095008075808) (lf 47834326425623) (lf 47834326425623)) (lf 3342667)) (node (node (lf 10403094675) (lf 1116987273641639980) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 936838891573641224) (lf 135802505322647) (lf 135802505322647)) (node (lf 1044961022799544484) (lf 7305793449980110340134) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3383707)) (node (node (lf 720662262378037388) (lf 125351439925300) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 6051225687487578062860) (lf 14161584323) (lf 14161584323)) (node (lf 811091) (lf 15571075256) (lf 811091) (lf 811091)) (lf 1026920779659116598)) (node (node (lf 3557072901) (lf 1008911876090445888) (lf 3557072901) (lf 3557072901)) (node (lf 99739700883462732043010058) (lf 1071971070456479764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3260681) (lf 1026943869671735392)))) (node (node (node (node (lf 1335435) (lf 6715389547731715719196) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1008916274136924232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 936845489583030294) (lf 130306155323533) (lf 130306155323533)) (lf 3490077)) (node (node (lf 7527046286980775231620) (lf 1116978477548781596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 9150612004428334268512) (lf 12819226795) (lf 12819226795)) (node (lf 6510321693) (lf 792723700276658212) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 1237015) (lf 100061598367796) (lf 1237015) (lf 1237015)) (node (lf 1581245) (lf 1044931879700398088) (lf 1581245) (lf 1581245)) (node (lf 136904835916005) (lf 891813893100847152) (lf 136904835916005) (lf 136904835916005)) (lf 94561490010123)) (node (node (lf 14966579351) (lf 918834385582129206) (lf 14966579351) (lf 14966579351)) (node (lf 15369576645) (lf 7453250294686092181516) (lf 15369576645) (lf 15369576645)) (node (lf 974935) (lf 1071984267951456326) (lf 974935) (lf 974935)) (lf 109960491614280))) (node (node (node (lf 9463472261) (lf 1116978477548339228) (lf 9463472261) (lf 9463472261)) (node (lf 11745452195) (lf 9150611991234194735176) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 114359276339222) (lf 14966972615) (lf 14966972615)) (lf 3391789)) (node (node (lf 1433735) (lf 8486322023603420708908) (lf 1433735) (lf 1433735)) (node (lf 105564995944592) (lf 14899126360) (lf 105564995944592) (lf 105564995944592)) (node (lf 141302345490593) (lf 114360215863332) (lf 141302345490593) (lf 141302345490593)) (lf 3285391)) (node (node (lf 12416458901) (lf 109957203165236) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 936857583271591944) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 114361021169712) (lf 15906676909) (lf 15906676909)) (lf 105562176487476)) (node (node (lf 12953329821) (lf 8486511180285328752694) (lf 12953329821) (lf 12953329821)) (node (lf 1035937878814244998) (lf 1071978766501003276) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 141303956185273) (lf 1026932874287022156))) (node (node (node (lf 1237127) (lf 900805693153017884) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1008918473831350348) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 122056126169114) (lf 1728595) (lf 1728595)) (lf 3440961)) (node (node (lf 14026940557) (lf 9150485875051465343020) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 6124994647185017716744) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876069) (lf 1044931881713664038) (lf 1876069) (lf 1876069)) (lf 3506553)) (node (node (lf 15944730714125) (lf 7114244148) (lf 15944730714125) (lf 15944730714125)) (node (lf 7121298999747529801888) (lf 6493920523659648335884) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407076245678) (lf 114362498351174) (lf 131407076245678) (lf 131407076245678)) (lf 136348502523956)) (node (node (lf 12013838499) (lf 918839882871832640) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 7453250299084138692628) (lf 128107132035269) (lf 128107132035269)) (lf 17249018049) (lf 136347495612427))) (node (node (node (lf 1663115) (lf 85769021210652) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 125351439925334) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 999907979665391648) (lf 66526426882121) (lf 66526426882121)) (lf 3490125)) (node (node (lf 12013723795) (lf 94565114265644) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 6494001586253917896712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808136231) (lf 999907980068044838) (lf 61029808136231) (lf 61029808136231)) (lf 3506559)) (node (node (lf 846764701413179532) (lf 136347495776308) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235342531) (lf 999883789067042828) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 1044946176975650878) (lf 2023651) (lf 2023651)) (lf 1116992771199516683)) (node (node (lf 55528894275589) (lf 1116998268757950528) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263389532298) (lf 999887088273063958) (lf 113263389532298) (lf 113263389532298)) (lf 3244301) (lf 1117015861950873696))))))
set_option maxRecDepth 524288 in
private def p28185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1002112c061044908860308220843f018410f422380c2088a120c07d04810ef603183bc8263017c098409980f2026204bc079012d027603c809c80db01740364dcb80f6372a0abc07b02ad0efe03183be8783018c1e04e1f86f6387a704c0431c113a3e0728e8e9b8701846e1460b8be61b94305810e9e2b14f42e9438589ae0e12789c64d0c871b243214f118bc23c3e1928dda9d9702cc2ae418b8316016416f8eca8787018c1e14697832a12b232bc0e908ad0d9e34b865686bf0d9c2e7835e8cef196433b4f0d80e20344125803501093c2e07781209e1309ec06e82bc9e0f03ac782c30505793c0e0fc8de29e0302c405a84ac9dff0174021806c8917122c2448de69dfb10fc28e4efb87ba01b277cc4611bd93bde0758ef5886a032274ace9501113bce1a081ac9de319b42f84eef8d963bb63338665069138de71b851c9dd7101422b460f80fa0a5406443ff80fe0ffa055c0ab0c1e048a774c0dd1dcd100e03f84029dcf018414b80c88253062c03981289dcb02d406382b89dc70a942ad46b58d6a1bac770c6f90ba93b7e21a84ac825303cc16f81289dbb14c46f34edb8056022276cc0b505793b5e150855a9dab02c406182b89d0b0e5427c46038c0602aa367c6eb0d9e15f2741c0c50186156a2afc0c50186142c2af461b81563a0c0d845e58c26186a004c00901563a142f2466b8da619aa769c1dd04f119c632c86709d2b3a540554ed18092097c0ee82048c0b1814055462f809a18ba767c055019a02140338ecd8bea17fa765c0f302413b2624b8ec788c2123a73bc0611ced3afe0618ebe846b01d411a4eaf8b1a3aba762c29904e93b0e15583489d83041c0a24ebf81620af275ec0e705790eee031843306e60eea75dc1cb09953ae62da8eb78b961b5c37586e89d6b0e8c27c4eb38c9a18d636486349d6304cc1b14e77852e39da37ac6f50da93abe2ca85b49d5b1be4347c6eb0d1d3aae28f84f49d530ac41a146d98db61b62341c6830d3e1bfa753c59f0bb107ee06d81fa8deb1bdc37a8e629d4b10dc0644e9381b23a4a73cc2a70ab518be0ed82048c1302c405b8e788aab0164304862f015615541094639846e02ac74286388c6f1b8c31b4ea3834212b2750c6250beb1b4c2fa412980ae02ac30781289d3f16441688e610b6917f637285fc9bcf15f42e58de70d993a762f785d89d3737443504e1d8afa38743504e998dca18e274bc18302ba02ac0438e958c061b8c2fd4e9380f200fc04b46078c0e02aa748c0f30bcd3a3e0218e0e9d1b01fc745c431019139ee30780aa8bcf179c05546138da6184a307c6130da6181a2f3c5e70c1107ee03c81731cf107de371860e83e707cc0fd81f7115d18560558e7b0be1179e2f3861502413a260c481209d0f1484104462b8dc618aa336c6e30cd93a1637286049d0739ec3114e818c2a1afc3174e7f8dca182a70ec6f70d9918c603f8e1c8bd317a43184e7d8df2082e37586b4840f081c008820a9cf71b8c3014e79808e025a73bc1db043939d637e86c78ac617b62f686c69ba7374c2d94e7380c60dcc1df4e718026009c1024dfd808a37f2737c5d70bdf1bd42f786e78dce172a736c39f08d539ae21f84ac9bab16546ea4e69890238f20f3c1e503ce162a733c5230b81399604684289cc716542ec4e618dae192637586489cbf0e6423545eb8db217ac32f83429caf172c25a8e570dd139762d585df060e171272dce21005139662d085d88ca31bdc3284e578dd61a6272ac1bd1ca704640bc464b8c960d142f5865e9ca31bd437b86469c9f0b4c711c5cb1c46192a368c6d10af91a3637b868c9c9b071c26546818dee1a02725c31706320b341204e498db6192a723c29d0481391629e83a30841390e2ee85c09c83175471fc5610dea1bdc3604e3d8b661a6e258845d8db21b6c34d445388a602d422e4e3b8b420cb417041df83be077418d4e39862e0c6c03e81dd053e09021fdc37b07f538de03f843906f6100a71ac5dd0b9138ce190831a9c6302c405a84a49c5f0c942e94e2d80c60eea715c6bf0c2938a605d80c10051389e2c784e71c4b172c3528e238db61bb2710c1df03c2162a70fc06308720eea70ec43b0805386e03185c10b520f0a70cc44301912f165fc8bc508ea2faa70bc195094938562ef85c89c2716a42e34e11815e02f40e64e0f80ba0f940364e0d81860732705c52f0a5616a42c54e0980ba038c0364e0780ba0f8c0364e0581ce0d6415e4e03853615721fdc07f08720fea700c4bb0ba537fe21a845b016212a26fbc5e10ba5129e03f83751bed128e25380c5094537f602e80e507c201b26fdc195097a37e621a84a89bef105421883fa9beb10cc1ed83ba9be7172c1a186e90dd619726f8c3290ba537be19385d29bdb12641fa8deb891a37a62e5868d1bcf1bdc3734de587ea14e26f1c58d0b6a138c6f0c6d70d471bac3514ddf849e37762e586430d921bba6edc5410ba5376624c83f50925375e24b848e9bab16d42eb8dd38daa374637b86f49b9f17746e6c3090b89372e08181569b93163424085b88b6f16342cd85b69b8f119423380289b8b0abc2b44dc383c60a741124dc1892e36fe230848c9b7b12742064dbb9b7611f423f89d49b77274424089ec9b7336e44c88481135136e623e847f132936de157824e9b6b083c11745b38b1a16ca1e7c3af079d) (ReplayFast.packedGroup 6 0x418e34f86c4a0c316a482fc5df0b8515963618564a0bb041c16a505b873e0fb282ccd151766091c69450578d0211e282ac52109e5414e0fa84e6a0a3007c10e504f8896132a826cdd10bad412e1fa8dc0979f0aa41284bc9979e2f240ae8b60a0930b4c32786e10b65411e2ca8eb8a08b166c81950438a7e174a820c07900fa09e4139853f203940fe353864ca07b1b5c2da503b85860b4a81cc07900f604640be502f864e01e403d902ea06f2f340ae8b58a06b0ab4819c5b51f3b3e7436e50318b363ae62c68eb8a05f071c0bd502d87ea14d2815c3f5091940a6083817ca04f127436650258dda17b42b050238d6614da80fc2790172407a810c4d109c5407e05682bca03b003400f8208a0373ddc29b50198d8e1bb2807c64f201d405e22d84249d9b00ac0338ecd0d7d405603c807b038205ea5bec16102b62df2809c6af0df5404605c80ad0571403e37085b4a01b0a740f1821ea0170a5c80250098096026a0f4c1e903d6162a803c58b03d60c6a802c1db043d400e7cd8329013140062558fff816211627fec0eb08b13fee06a8c9c9ff3037412d809a9fef16742eb4ff5832603227f9c0e7032a03227f8c44107813fbe14a82b89fdb13446f14feb89ce3fa66f085b49fcf13442724fe5855e37ca7f1c5631fc317b436e4fdf9d5a123a2fcc6590bf13f7629983f89fb700ec0874fd980fa0a7c064460b879a182a2f2c0ef01e62d52055c05701550546077815f031205442f281229faf091c0ea82349fab014427782089fa701440144fd189b63f3e2d6858a846f0a040e98245046d3f3606380b5043e00440364fcb832e03f40984e7b830a39ec0934fc98a6e3f1e195823306293f1634a86ff0d261acc2a485351f8715c42ea430f861e3cd215fc0dd01350ade15f80b3056d3f061998fbf858e0c527dec09502fd3ede7db83689f77152c2b14fb99ba217527d2c1cb1f493ede77b84ca9f6b133c2714fb38d3a1bfa7d8c5df0ba5203e2a485d68fd30e6423947d78fd201cc03b87d708c2125434986b3101d3ebe2c284f29f5b0a7c19e4fab81be11627d4c5df1f4f0c2c2e24fa58996131c1b48ef706c53e8e2c886ec88233e242084fa1855e3e7e3768f9d8bda15a27cdc0df01353e6624b84b09f2f1b5c7574f95873e11ca171c2c3065a0b8a7c9c6ed0d6614ea7c8c6ab0c79203e03b8075101e14e62a485389f1f071c1b14f8d86560c5a7c5c61f0ddd3e2635586789f0f1a642584f858dae16ca7c1c11d08e13e0626c84d700513d9e24f8f669eff15fc27c4f7d823211b27bdc2af04a13de619085d29eef1acc3764f75863e174a7b9c67d0d253dc60ee82409edf01dc038840e9edb01dc03a8f609ed71b6435b4f699d6e16ca7b3c07300e206a40b44f659d921a447b1c6d90b653d86268853a9ebf01dc21686029ebb012c04c4f5b809a082279cc0e91e712e9606680d517493d660198057019e3d5c36881f70bf53d5e0b0808486630a141a08330806f0344203803701113d560688407006e15527a9c03107920ecc77880669ea3043469a83cd1a5d04361e483cb1a6100e601c810c9e9f15042134f4d816a02cc2ad4f4b81c6381e0228e069e930ae406384569e8f03ac15c437f86fe0df42c54f4588660ef2086c1f102193d0e07582bc9e83017c0ce80c89e7f0d5c2e94f35867a0c8c79a42b585360ad279ec0eb08ad3cee1a882991d793ce625e81cc9e6f0cf479ac2c706353cce14c82bc9def0a640d08ef69e63068470c4f2f81ea04c2796c4431e153cae21f83c29c330a9c70c4f2986e63c9e21f8e2c9c1f03947074f25886638b2791c2d11e43192432e83429e3f3a04109426f84e209bc2e94f1d86e638b278dc02707553c2e153855c8de31bc40d74efb8342129276dc37307853b3e2be864684ef10cc1e1427384ee17441394e97812e027c06f8e448de31bc4312460b8c16019a74ac4ef040d1bde06f841d01351bce2ff86f18c1a043a375c5cb06f319941a2437786f20ddc2c546e9854e0cf2372c6ef0dc71a7425843018cfe1bba17cc2f90b060c022aac0711d290a4614885548db7033c74b4129851e04a2369c0711d9d1b460c28f0a8d93018c77d46bf80e23b6a35cc04d0409019e02a806689cb163c272415180e60542044c071011108de03a82368767016c1d9408580e202121fcc07707f10ec602d83b0876b016c1da421380b2084a091c0570245049602b8124824f015c093412180ae04821fbc07707ed021e038808685ab164416a42d38b220b4a16bc59105ad0b462c882d08b6b16342da45b98b1a16e211cc0750471139e2c784e689c3163c27044e38b1e138a357c6db0da11a9636d86ae8cab1b6c32a469f8db61a9233dc6eb0dd1199e375867a8c7f1bac31f460d8da61832301c6e30c05199633386648c9f199c32746458cce1912310c6670c411a7634f869c8d2b1a7c34a467f8d3e19fa30fc69f0c3d1ace36486b88d631b24358467d8d9219f2339c6c90ce51a9e36486a68afb1bdc2be46ab8dee1aca345c6f70d55196632c868a8d0f1afc34346278d7e189a334c6e50cd1172e37985ca8ddf1bc42e546e98dd2172a376c6ef0b951b3637685ca8afb1b342be4e8981e6015c7444f198b52399a723c07d1c8d3c5e0288e069beb018c6fa409f80f2027a04dc07901350876030821c87fb01fc1fe440180fe)) (q (ReplayFast.packedGroup 6 0x2b345fc872b0976018c1a590e31abd0d2e031834b1b361cac031834b17f22b340308cfd1ac212ec05f8019177208a465b822b0d723d6c7a8853f21c2174a5dcc06306962b34395806119fa006486d8229196d0d2e5fc8acd0e562fac25e805f00ba052c39583cd17f22b3425d83c5015e018c0058cf71b0e3c1462085d3201e400c08c8bb9187a0d2c6be4c3d80be018c61e80611a020b7c3b6822b0e0e08a469c808319760994390500f80c601846808229201e32ea620c0c1015e3102782c06300c234041158d39017e02bc7824cf78e560f345fc84bb078a030405f80af00c6115c86a8cf71ea23d0c1abc3571bb60ae267bc06300c208ac67b50d5815e0f14060845717f22b3439584bb0032436c20d90d521cf0aa41158ecea1ab174c031806121ce0d5c86a50e780c6018485b90d599b230d61148c9897d712ec03190d51ac512ee05f80630bc22fac87390e9097630d2874c063216e34ca873c5e1017e0f2c60984bb216e34fa609cc131b512fae0308beb079608ac68584bb1a052fae0318061045633fc25d8beaa1cb1bd475750e3827e132a59ecb43078e2cf2870c3571e85403e00c83a31eb52cee807903a8e572b345fc81d9078a030405f80af00c6017400c8b4b165a2d0459a83c7168e2d3c59d90db21aa17342e785e11e861e1c22b8b1d083a0abc13e872aa1ab04fc2634c418836115a5fcc3c5018202f45fc84ab18812fe606080bd00ba2fe42558b4aa1a315d41694bf9a1a20b745fc87fea1531b5c324903a97f311fc3e64beb80c6018467d4acd80c62b345f4805d00c62b345f5805f15b22b6e25e814495b30f148544acd959a0f2c5fc81d9818202f425641d783b2075c2be4acf8b6615f436a4acd80ba2b6c02f8acd21a243545678ad908ea2b5c25e87cca1ab017402f81a30289434625782dd21a2435402e80c1015e0f1422d8b44a1bf135427a50b9a1722c2a86ec71b03521e6286cc52f0a5a135427c46db80e61b6a86bc4cf09c1435686c83cb0792435c86a83c5018202bc030801908b6340c6c490db045232fa86dc4ef1eb5436616e90d1078a0304057806321b5435e86b90d8a1b7116c6c950d985ba43440318d9aa1af0f2c1e280c1015e116c6d550d5878a030405790d508b62fd228dc64905ad145e28d857f0a2d43561e280c1015e018c86a845b17d143561e283c921522f9c86a82dd0a5d43560308bdd09de08a45eb50ab89de42aa043c161010d434e2ca85d49cf70b7c1478e7aa1a3120423d87dca19f150404a8428869702fc05e834b0679432e36b90c98c920b42584c06100ba2c2457d822716391bce0fe84e6810f1bcc04350c7892e3a7282fc5ab060e417a791c2c31e4542ce1588348980311d46004f5386da3d4a767c06300c201745818c87990e08b466c4c099d9e0b423b9d0b30ee6147c60447738ee611ec86550b3a16630260058019041202fc057806300be0af48638229045632646018c9d08ea302486550b38a3e149485950c7815e02fc15e805d0016006410490c715e22bdc6048765041e0ac43c9476585621d92863c05d044e2c6460490c703f21ddc1078802a18f1cf4107875a9a8f089c1148b1a99eb3ed4623d03f05a10e361b6838c8ff30cac18147738ee6083c3fc4c09818202bc60442dda18e0b72604c52308b50b76864830b181201846858da905ba2cd405f822b18273d0c6a34c0985ba2cd467a8c4100be2cd4623805f00c2304c00580190a4a08241148c0899eb4324185806305ba11d46ca8b3500c2018c67f80bf045630d67a18d36966b018c02f805d16962b9c23a8b4085bb432405f80bd19ea0b741858309067a2cd43b742dda1920c2c02f90c9017e02f43c382dd06120cf43b7832d18690b763c390c919ea0c243b7874d045608a416f82dd1e4533d605f80bd00c20c2c1848787067a1dbc1968cf4a19b149410450c9a18e4322620c05f00c60304057845b1b5231046ca83cb08ea1e72864c05f00c601846b98d6d1ac630bc6778475219216a42d590cb8faa083c3b750c99ae6018c6b1805f185e11d405f85c50bbe1e1c7a182b11a4d431e06080bd095543162558c2e966b017c02e8ae705be2cd2861c0c1017e018c03085a90ab6146a860c54b0ba942fe1968e59217b0d0c85dc6650e0142e61138b1e9f7b0ca47de50b7817e02bc15e50b5845608a464950b38ed2083c3d550b180c60184857c4d50a3142b61158d1ea157002c00c8208a1530304057845a8663061c19850a78b0a16240f650a586420c5a33ac01300360084013866b9b8e11ba1fbc3f7071a19ac33a50a388820ef2765c0b51d9542861ba83fca13f079c10e509d8646174a84dc3830b1542661448212a12f0404098509581b201b2849c6ed0d6614d2848c6b30d253f0618f8fc0a11f017c02e81cb0289423636b86a309c1422e2cb85b287db1784717427787da09dc1f8508988e611941d550878b5614ac2e0508589a21382841c38909c1420684086a709c615c42bc85b51cc20b52840c64d0dba0b5483fc5750b6941f60c98fd8a0f741ec2bb85730d6a14d283dcfc520e541e63618568a0ef17440bd8179008e026a82ac4d520a941d6376867d082541ce24b848c860312741808dbca0e3151c2698534a0df0ca42a0809504f141b61968344a0d7012c04f506986c2419e1548562a0cb3344674853319e5) (ReplayFast.packedGroup 6 0x43e42b6856f0a76456e8488492a1f31b9c7c9868d21f142ae86090ab0df545661cd9054a2af0bf48aac19701fa055a8a9c32d124d4546074845a8c97192c81d514fa0f625aa868c67b0d9a1b5c72490d10b69451628f84d52289343628f8d0ca29b082c8a5c6c30ac143062ce90c0a29313443a551479f6a158c1138502a28b16a428951438a96282a8a0c64705a144fe0dc830b06c544f628d86d6a277154c6c751398026082289bcf3f02951bd637a85b2a26b15246c7513383ba13e2898c51d0a2a148c716512f817e00a2896c44b098544ae2918514a2530e6c27c512780a210a2892c39d085142a685485b6a2473a9c4af51218a72152435986fd0bad447e10184f8a22716841969112a23b152c7fb511b83de0b5a88cc67b1f2d1d160868744a22f0ac47cf5115852a0af2384c10d0e113dae7b58538a21b163c8865113841e2baa888c18f0399443e2bd82d2a21b13447c94eb79d6e16e2885c47d1ed144260cf81309d2f011c74b47ff81ae1ffa800c0d3035d30d621a9000897701e461a4089806a02221abc357097541ee2a4907aa20f07042634f5780663d5a882c4610929440e24b8490a2030a2c11a46d380561b4a6eac58d1ba9428e24b84b483cb079485144a9833612a287fc19b02ad43f614d8e04a1f70cb472c500381be400a79cc1951e711b4602b86d08d93038c36446bf819a1afa573c50715cd425601f9094a1f315dc24950f388860a840644f6f820e11c233ec67d08211cd603b87db1b821faa33ec7351ede19f47d150f183fa094a874c1db04393dde2c88f768e6b164403b80750e6a14f43e18f6d9eee14e23accddd04a11cd639a8591100a3ddc03b80750a711cd67b687350a821d643e14f6d80ea01c40fe82530c8a1d762c885ca8e6b1cd43accf6d09a21adc34f874a8e9f0b1c17d474b83f2138a3a3c5cd21ed104687490f121e61d3c3a3807700e214fc2a087590eba1d2c1c484111ed943ce879874b09321d4a879d0f321d143de23585810b8943d62a48560a1e71504878c2ad0e3d43be2cf85d48e9f01dc038875321de1d2c24c874f0d2619f4207474f8ea643bc3a5849900e601dc24984610e9d43be3a9807300ee14f472f87590eba117c7b686bb0d2a1252876c46b21d716042e050e98eba1524874871f00ee01c403a82510c7a1aac29c50e98a7e1d643ae8f6d0acb082c2b250db83ea3ed286ac297044542de011800f0411428e1738220a133076c11040a981520ed27f0c5691fc216e27a8c58905fd3cfe797814c9c8f037c04e4d7b83aa426268acd691af614cc68a4e198a9615245204dd38b5a13542894c8781c60af21a5cb490696365a61cd0630ac530d602e80d91c3130862c58377182713740144c118a12428a5a0c1e31c8d2c26643822b186912a621d84a88ab3156440e81f9104d15660f881f51075155e2ab80c70ab12bae2a585d70df6195435282e10af2140a573c57f0b0a079c56dc297043d2b660258096959b165c267908d0b692b2e1618de682a311641f4410d82a22d04086805f00c22b2c1e58c11079230e41e28c3f159a08ac6104acb80be01745728ad915ce017c02e810715b51ffe0b090da8f9b374c2ea47738036030420144c180e201dc5cd4151821a2d04083806102a20f2c26087731a06423c85b822b1a7d1dce086810700be01740a2810d020e130484784bd02a22d041e580bf00c2342c1158c128e570b743ff44c1878a0304057845b168205441e580c1017a12946d444b780be01743e685b9028a1b7c0d1869d096d05465a0806100ba435423a84c10e562c140a887cd09023d443ee830b06121dca0a8cb4121aa13040868475020e02f4057805f00ba005c00581450382055c57581511596025c04c83211bb612fc5a344c1821a43545a08475020e018402f8f3f03462b6426084bd211e1e1c58487dd08da16042c490e7068a0cac181832d0edd439e32f90ab8db23aba584c107017e11b423985810b823d0c8558b08a1ab0434083805f00ba051402e8b45078a030405790d508b5438e1a484b90d3a198a86ac05d097a2d2a620c32b21c92b3662080c1017e02bc5668f42a01f35e46b385331a253d4602e810d020e3b3e02f81489683043402f8b4100ba041c0a44b419ea22d04031900f21aa3b3c69c806300c2336411490ab19313b3e86a8f511682018c0308ecf1a0308ac6804ecfa01e42ac76750db8496021286ac10d020e11ca807c359216d05d60ba85d29d9f439c0318c351d9d3d460868f3f820e3cfa5a0c05d00c607645a04f3f80ba017c0a24f058b0211b2043c033019e021a730c4f31b3716142384d8f8b72361e7f085608113092c0444d0d89aa13ca67ec6dd0b710d6e1ad8f3e99f30c8c0ab4cf78c9e0b5a5fcc5990b652fae2da8e6105a52ee67f08eae959b116c1f682b88e5701741a58b488977361c1e68d9a86af0f241e58d8e86970f2c6d5410d817e2b345fc872b09760d2c1e5810d06ae35ac70284ca86af0f141e483cb0976017c02e83571882174c5f5814b017e43821abc0c1017e02bc6ad8f4306ae115a086c72b06960f2c1e48061177233e4115810c97731cac1a583cb00c22ee461ecd0d045635225dccacd0e560d2c1e5806100322ee466e90db0452327a5dccacd0e560d2c1e5806100322ee486d822d19152fae25e813f1ae52ee6115872a8697))) (q (q (ReplayFast.packedGroup 6 0x291c6d2859f242e175418386f924da1924931477384a249c43b98c610b220c8c2a490c923431bb437386b31ba21a348d090ef148d46862a483f51bca461429a8233065615dc18c814f1bb143262a48591093248ac523859f08c2175437c86fb0c92369490b830713420b0c35784cd09a6297428f91a109ed3696523859f0baa1c0433288e5055e0d0c85f832b245a2682630c5911c8a14f421380df1b4a15248648c612049369621b855722b2116a630cda5091231827b6c3f509323db437686e704661acc6e89269062948fe2da8fbf8dba3b462f690f49bcf3f8c75742518ee616444838a8d1da22a9412883a314be126437685cb0bda193c6e28a03060e498c4e04aa183e20b42128c591064629e42cf846104a2280c18385df138249cc1618a5f09321b9c74e8de71ba21a3419584cd218217542478aa10a8a053c28f85a90a2a2d0418c425194f2167c483832304a2297c24c86e71ba243ec74e902913810946157853d084e34340408aa10a96159c36186c10c7e3744128911d22c608cc1958fbf13813b462c88ed107460e7c52f8a37093245e475b4ed1a4f61644768923ea4f716c42c885e324e648fe52f84992231446e083911a9da3165429e84270b6a1b742f692791542135475a923f13823b447e052798a96158293bc5190a2a49d62208e2c9c97030c0d08e4aa2b314f48ac52738a7a4272904d163065a42f2814c32b24591dce3b99209205149c62a48d879b0e3aba92fc5490b421752904c3230a7a0e8c8c9846b08e610a40b8925ea0e7125c373868d0dda1acc8819073029e15dc2b9853b1d3a08cc904526f88c23f14246526d936612644d04e9f83de3a7a935ce2104094676161919ca4d30cac8c2522d8b560b1c191922ca4cf15242cf85d6a4cb0c8c320865f06860d2419581a3062a05fc119808104a146162a485350ae2175a1a3c2af0646190432f8db704aa08cc040831502fe0cac0d18346a0531004013801323090b562c886cd0dda392432182d504a60204814526383e246da930c59b233d48b618a8b412459497e2c28589070238e4200853d09f1497601482cd1841496e2ef8f74a4b3167492bc54b1c8149562ca8de2a4a7127c24e8876a4a311ec6d4524f86ea1002926c59d0a963ee2925c67b0df24302924c2af03fa3c8a864c17108e5420608390809bc73abc6f186d70af24322923c907153a3fae0fe9081020e3fac922c38708e53fae0fe8feb0de615d4623524385863dbe7b782d2a483011c04b523f858614f475a81ef233948f62c2846aa477127424b8a56a4730cac2f552379d5a176291ac49f092e2222919c11908e53e2e2c88f8aa46311f42408a24a45f127424b8a52a45b0c243a7522ba456126424b8a60a4572a3c24e8a58a45326ec19689fea44f16b426e858aa44b2a4c24b8a9ea44711845424893a4462a3c24d8892a447125c24f888aa443253c24c8962a43f2d0418a520d8b0a1604906521d86360c5c14f8240a437259424b896c9073486c41c849b12c5486e24b849f106d48664de84971369485e90a89e3093227da90ac497093a2782909ca5b09322a22908c57b2401483e42b849710b1483610c851ca41716347b4520986560c62900ce490d3e0b5490084e4a40f0e1c7f4520588fe29d2901d1c71fcd48061c38f6ea3ff0b1c19c8314a3fb47f443c849d112547f6250849f14c147ee6e88e58a3ef47dc24e849f10e547e624e849f10a547de52d84a1111947d62d68c20a3e706a483651f1a3e2253c2508838a3e3127424f8832a3df2544250883aa3db014402684709f1b053c7c651eb865a37ca8f4c2c70b56162a899d1330481479e182874ea3cb164433d45eb8bd616d234dc69b0b71478e1968f229fd33fa484251c1855247028f0c1f91e45477e0df817ea3bb087428e513389b244ca8eac64f23a9476e34f865ea3b3154c2ce85d4959f0b0c56751d783ea378a8eac57505a1474e0a78318a3a3036c04b51cf85820c6a79bc1571e6e0c62183c2c71f820ccc2d5830716820bea8e5c3af08fe472a8e6c20f0a09472e2d986dd0d6214028e4c2c30b4a15f28e3d03f05ad471685e9162a3870b1c2d682fea32f465c2db50cb83fa0b0c86585b2a383068c1a451bf9f8e175a8dec5970b6946ee0e584c6a37307f48dbc2c305a1426e1c0909a99ef33dc2e550718dda1acc83851b5863e0b1c1998316a36704343b451b1809202628d7c2c3234146b60d486eaa3570cb437551a9a07e0b528d3c32d0c9546960f7827aa347037c04c51a183de0b428cfc5911ed146768658eae86f30de43804f3782ae3cda8cdc18f03260c628ccc4d11c4b389427151978586432a849c4d1212546561c081031c52100a8c9c415086211ac8c8c4650805463e218845aa31b16a428e518b816a100a8c4c1a91901461e546847d14e144f689e85b2a30b01fc6e3846b08da0dd408a8028a307167c74e4fb39f6612c28c0c403086210a28bfc0c506793e0e1d28f829f630c947d8517d8d6e1a7c842517b8b1a163c4bc5179890211fc53c5177821a1eba3c0c10d0f0145d608687aca2e7436427d51718b1a16443af510b8b32442a8b7c0e500d945b619582e0a2d70b0c16a5169889a03228b3c32b0bb145962ee85d2a29f453c4b951638b420cb42eb5161836603228afc15302f545761c18402a1f31a5437f85d48adf) (ReplayFast.packedGroup 6 0x17542c8854912ed40a6128832311f62a444b282af0a92486c16385679f92159a663c9330b22331a55ac32b245a2712129c1b3029e094c2c78ab521f2125c8e788f50a9217bc81450f991da23fc2cf84d10a92175437c86a324660e1c2704ab58b1e2ad424b9318956b0abc1289309156a167c2d08957263e43e2984c96903fa04649198f7d070e162498453218b1e19ec37c90fb21f343e453889a70a9248b498dc32b0bb543e62cf8ea70baa0cac2a4922d1371094e12988c7119243e446842538b1e4c6c24b89fd04a624bc98fd2330df207f41c386a31fcd4c6e96693198dce1a346eb845f1ef943e62cf8ec90a9243e2966c5ef04a540a687d85db205222da8e7c59f1d921a5437f90fb1d4e175419585491cab48b44604ab58a920aee73a85d484a727ac94189fc836706cc251832304a2094c2c882bb121a23ec55a88f09a9b15243acc59f1dc10aee12883230366128c1298591198e0aec6a691cf24363a7419689c485770c8c2c88cc7058e0c24916831b067208cc08c93031caa0aec0be80810eb2125c5368a2b055e11ec692521b8b22353496691cfa5a648626a6c59f0b4226aa663ca0713de27e455ac59f0a92125c7704253926622bc4ad89772436167c15785490baa1be433d8ab51582395415a41b389460c8c6a681b3058e0c6c71c8233023248cc981817d02f20e1c04081a304a6331c729c2b11ddd0b560fe82d483674c5c1918fad0366394a891d0fb1ca339448db4d4d8b1e3534916832b2466448c1c390850d4237442a485da9a9b0c8c98c832b062e0c6416082cd04820a54150931b22a635348e7531ba63a163c4978937122e24b4268925f08c2404a98cc58f0646448c98c91cf262e4c6a98ec59f0b4224728e7c4d10b1e22ac45088a90b42473c87d531ba246487418d8fad047e02c406282bb0ab6353298cc4d10b1e24bc48b892d0b4239648e7c54908c21be410586cf239e4c5298bc5891ef935362a482af1a994c562688536998f231c0fc88c508f6331a989c5490a6d448e4b49123092e17ba81fc1f9207d401e803921c84a707f437982530c8a1aa23acc2af0eb14c467c1839325354be697c8568a07f46dc81f9020988f311c8104eef9dde15a2987c2af1b8a4c3697c8342a617418c2b450238dda13448115309952223fc273869f068d4c1e26985a50a8e4c161078502a6070e649195301887a426c2015169888e45a297fd0910a694bf61bf83c2a5f7163c8cc51cb8b32472a97cc5ed0cc13d962cc8f64a5ef0ac47f052f585622312979ce7521814ba62b186c325d21b02978c43b07fd4bbe1c390d8a5db10c41ff52eb8a92379a974c20b1ba23fda973c2af20314b96346848e9c2b0c2c70a52e38a92458a970cb4125bf0ba418a52dd827e17127d6c31b1f5a0c5a96dc59d1445450e1578562939327242d090fb228617524e4d0c113914b6634586c0a5af1b0c7dd52d5855a0ac446552d3855642fa968c5571a553f2636186c1041637442ea85db0ae23f22967c5a1259b1524770c67b1dc14b2e152821ca5930b0c72752c783ba4a22962c4d509ed473e11991cea5870fd42064fcf89aa3f3a960c5cb0c9e0b442ba8f68874f14f40098091074e4602127c2ad049d2bae2d08aea9c9702dc725501780f201fc05680bb202d472e26985472395005603d801525494afe0308b41257b4a6c18a52bb803207b411f80c8a4df01ec05b80b9067a4a928a7c5e324e51a6e03d801f2439094691983a3073e0c8c34d845304a2128c9378abb254e046495c867b0d3212d40d1817f2012036494c814d06123f2a34dc25124660e7c1d1914f24de4a9c95b869aa573046472a900902f94ade95b848108f6258295bc949256b11f449e52b392d611f44ab52b189a6151c29b52af8b36482a956c46b0b9a3eba937c96312b2253c4b8922107ea49ba955c963129e37644b8514f92fe25ac4aa83f5229d4aa62c68eb6a54f127424b894ca54b0c5c18c807d25354a8e03d807d06314a86191929b0052055490e529f92023b2447b529d855e499294dc2cd059e00a294cc1bd02fe03640a2529789b207b294ac49d0961393e2c88e4ea5271b9c3468ec90926277c1fa89f2a5230464191817d243a3954008809aa51f127424b899ea3034604213528d81be116a945c90714060abc1a15289852a0902943c5990b3626a293dc6e70d1a3762928c49d0dc909462518250a0e70fd4839507587ea41ea748c0571d210946919839f074609442c8907508a649ec9289285893a3b4676886eca507167c2a485d4a4a30e7c1d18a1324a2291293dc591092e0c8c37686e70d663744346927aa0eb48cc1cf83a304a2164491d9075145e29c4887c6ef08f61b8a83ac3870b220c8c2e586e70dde193c346869d250641d472b8081034605ec0bf814f020e443c2475283873e0e8c50c84b108f62932940c6e71ba249fe2a490d29fef134c2a98fc91fed49f637685ed24d149ee2a485d50bb615c48e9c573065614dc6eb823323a5479e28f85c6a3bf04648ef4f6f88be15ec7b74773829e0c5a128c2510ee623e42a48d87151e479c4fb830713660b0c9348da50d8549a61568566a3cf23e415791e7241226ca8f3c8f9055e29ac8d0c59f245a0cac864d0bd0bad36963248aa098c30ccc8f347738ee60e8c12892710b220c8c2a491a10a920e8c24c922b11ca)) (q (ReplayFast.packedGroup 6 0x271c0d98a9f0b1a0c8c54488e114e9422e9818a32938f0aec0d98251138e2aac848908b092e2a42848c47d14fd422e12882bb138e29fc12881b30576271c5558599233e25da4e3c2bb04a2422c24b89c714da11f489a508b938e16349405057820e11b2803c58d22153fb6040817e938f094415d81b312f216447f682c7138e48949674fed857606cc12889790b220c8c549922511c22a027e8cfc706853d8e2cd85b491df168447742bba62e0aea2b9cda508d90b5629a909109210aee2b982d505763d8a609c49914bd0aee60982ba91df07f489542bb8ae60b540d9890903fa2a3c53d84610576270c2d388ee85770b540d982bb0ae624240fe8fc1168231842d68aa31f6a3a6c8ec48ef89a2163c47742bb8ae60b5415d8f6383662a9412892469e07126493d4da5820e393a15dc2bb18273f442b94a058b0a119493b48fd89b6304a15dc2d50366242450282bb14f5238623086ef23061a543b9c32b0ee6123a341c5ad0d02374423084790bb2047c3fc45738d0615cc16a858f12b2258c230847f12824c0c9109291029e37a4955468385aa25c42b982d5115a25642cc8da48ae70b540d98972881b1a0c23c42d586460b542b9849711fa103423e88e111ea16542c781fd1d3a1b34377832b1c921a5418b82d1029e15ec24748e185aa1034240847d11fa15cc24b858f1e060c8c46b923302324c0c95c846d11c2053c22f927a9e07163c0fe86cd1c921a7c16b8fe71d6f041c9224cfd88da05b4803494b89a2475a47ec2d5081a11f44af82d5081a15cc0d9847d092e163c95b923326060e1c377894b0cfe4b0a37ac5950de910362b982d50b2a125c20645db99fa138a2b9c57305aa06cc75b85950bb63c0c8c345db9ec63f045a08c610b5a176c47f8a9503fa133c8458de109c5176e2ca85db03fa44ec47e4f638b2a3d8c7e8c5951e053d8e47f90cb13713ade959913512d115ce16a85730b2a3adc47f8f0389a23c0a75bc57303fa495416a45738ae60b54191869b0b1e06cc3a892b312d2255c75b92a71ec63e0c2dc86d51ba247644b38fd1244e4a827b1c59508be16047b186fb1d4e0cac18a8b41060616cc08f85b7a0ae1b522b9c57305aa476c2c785b711fe22e447684d1058611f4567904908be041c90384708b6f476c0fe8fed23b626e48c390ca8ae70b540d988ab256624bc48f85b70dba122e2f68dc485ab45f424b81b30b1e0c8c24586cd0dce1a342b9823305aa053c94f8dd703fa117c2bb921085ab163c33d86f906460c5c19591830bb223dc2ba82d48917125c2c7897f12c213443778695091637028bed1c50366240454c8a7309a225ac0fe920113763f041198b4118c216b454b855322fa4762900c59f22571344161925f0b1e1be437d912b0d9d47160d9896b120207f408c91c49ecb11f47b251db8b32166c4d351cf870e1a7c27251c583662a6448089ff0556499434f9020a3430e1c91951998a923dca8bece7d0a6d33f63538cfc9ee7163c33d86e723321b0c3558563048a4c527b4d17d262936960fa85da959f166c56745db8b663784810440d8b1e3da2183cf73081906ce2ed81b304a246844b68307137a0b0c4818a9d14ea169c2a485d51b4a1be28d0c1b304a2176c50091c5234226f2826d04d0d8146862ed81b304a22a742a48903055e468453a51c58bb606cc1288a0112060abc54e8907865a15248e245db9f8606cc2ed890712e2280c0fe8a790b3e448c4e0922d0656176438086652515404e163921f0e9d30261588c39204123be1618c088bb7176c18384d10b1e06cc80991cf11de22b28e7c1b30bb60c1c26891cf1352256416181fd05a21934353874aa39f167c8e781fd20e5473e2ed830703ea476a809c4d112c623e453589b303fa473c37d925e91df23bc80988baa3b74c7483950f98b3e11847ef85d89ceb476c1a145db8366134487c922d0656485490085db11de167c2ec86f90d461d2a2edc2af0a9239d42ed5201915a3e849005215919627b449881fd0b3e41ca900d26712b143e6268858f2402485445688f911de22ec2a4846122c643e437d5215855e152473a916321de26a2900c9f713da24c44c390138b3e118480951d3865a26ca8e7c2c30b1e43e4895c45f240106ce7e181b2a1f30b0c2d386aea0270b0c809925ea0e715242ea8e9b20413f0e7d48e558b023df255acfc30a6d06ce12881b31caa48bc87c912b239e2ad42c8907512ed2ad6191867b20e61be453f90fb156a3a9a8e7ca4912a2167c2c88e9d06560cb491689a2a25729b42cf89650b223a74195832d245a26d287cca0713ca41d44fc448b892e1b9c346867b0df2167c7538ec909160cac0a782c1062d3e8615590bc9cab06cc8958e55239d15ce24b831506360cac0a78e9d0ae6375a72ac4970b1e0c8c7d090f911ea167c74e832b065a39527d0c4970b1e3e828e7c1b322564c8424e923b148a238c15dc5490b3e0abc15d512b864648542c792cd0b1e43e44f9859f08c219ec9498e9d0d321be40a7832b096243042ea8317063211ec50585450b06161c5a0912b13b543e624b858f0cf61b9c37c868d0d5613442a485db23a61752814c2b10ac5331e33d82538cba3b0a0d9c25304a206cc0a78cc7205243e48e788f0a1f340a424b825121f229fc4ad85490b22486c33d922d0df24c6a87cc4970b3e3b2434a86ff0dde) (ReplayFast.packedGroup 6 0x3e962f08fa4a40f163c33d520389321b32900c1ef046609ca259c1a9093e12ca79ac07900fe109a5a6c35716990056191807b00fa02dc05c8f350029473e06c809aa38b135c1cb84f2a25f02e4897519f8b0e15fc17e4f838b2a3e0a8c3c327038e05fa8bec5ad0a3145d626c820109e94586014815525491fe63fc85ea8327064c7d6514b80da0512895c3a30851434e1cb8674a19701ec03e831aa16b173c0bf4fe780fe3f9a846c1a1062d420e1958dd4a0af01442794fe786ea00a21c0c38107f93f7e2c284f89f932cac692822b19d93e0e2cf91c49ca30a8c10f4c3d987a2d32171c5a105c52bce2d682cb0b1526364c68af3216a3212725c1f1045d0406080858a85970b2416546f780961bda714c19f02952636714898c85970b2c0144e3b854a087a714c22d044e2c0267ecb2f1a522a7e1158cf094eb371c014811508d9272604a8424938f162417d498d99aa42d458848f5833e0be2470c6550df503e607c80fb0b151fde2ca8a748e6f147c2d485188de706f48b0469b86120bea2b3ce5122c5107e1078e3a868f0ac485f433b811605ea0e2c51b0d85023620f808c836f1524720408d811a06cc3188567036e165437988e111e906de0db8567058e0714507897f023211cc1c3891503fa1cdc1a341c5836618c419182c70d361774916833b067245d40e24567836e0b1c1918549138d07161038251038a132a0dbc08d036606dc31887f70ace23d646e847f11e91fde04681b7036618c42b3859511c21bce4a3847f12bd159e2ca8119240e11ca23cc5990f3906de2c781b71fbe134423c88d31166230c19682c30b42203c37c86490d9e0b4c293c45f20ad11e67ef832319fa452c4778567131906de0db81b30c620c8c29386f30b123e0c235839324de11e2379c1b3064645942ee8e4b02a607043fb41b78366177419191651c522a7c0d9832322ca177434d8e4b02a6432c3fb84ad036e031c221843f08da11cc19e85810b0a11941c383a5257e147490086f30d4237444e44e2983660c8c8b285dd1f922a7e2c482cd059e3e0c2358393083638a42618a9f09593f260d9832322ca1774725815321961fdc25681b7018e11cc19e8387062a08cc2a48f68811b06cc191808d0bc2174c2a1808d083f06cc19185e10ba6071c26584c7083e2a7c3fb817a811b4c5c0464de389a2420a046c08d1bc6046423983870b721b5c3518f6d83f2139a6f1c08d1bc624dc45885b90db2046494e4de389a2046423985b9070e4232318c3990896397c23984651bc61734214842102e618c42624de38996130c0b98631084523860fe8de28a4f043439341eb8466461a046cfc9058e07ac2c78323011a23847e482c7011a07ac2c783231eda45f408c8473070e3f9c353869f0dda434c24c88eb068e27a2206c58108d502367e482c703d60c8c046891512fe283c54381fd0b3e103429347378d3e1bca293c1fd05ae0b44083857908e6473c1a3440d8c9a191c3218dd11b6e3f1c2ec408d9f920b1c191869b03d606cc08c9303038211b4239817902fe1cdc22f8465074a10740a9808d254213142568e6b08864834293806d028a0d2c08f8a270a9210323fbc5cd0fee432a7b6c96b1eda25520dbc323036e05b47d64fc983d648547ef858f24361624160846d08d6467c08383871f92480c72784992255486e0d981eb242a07041918119252211cc0bf8fcb2532402290ac1b3061a485454f84ad089235aa90ac30d1ae548462328e67872611aa67ec3230b1211ac72f8f83072645dc937929a83d74c5c0d9832322ca150c2ee81eb040e48b419d9215038b06cc19191650a8648b419d85dd0b56171417481c51cce12b42218cfd0bba161490890871cd64632733c1b30646130c86584491ccd48563fb84c6a42317741cc912d089611cc735813d07d107ae0d985dd064645942a18e4b2196054c25680c70892110c21f833d09960c540b68b41048211b423981eb073243ac8c6852aa40324dc45892d3124d476e53391d787ea2a5a8e2c59d1509467e4b0896b1df225527efc9cd141e0cb47ef518787e614ea8c1c0b301620cf2470ca99150e2384534517d8b1e44ac0fe88f711c224028a5c9390ace22ca39bc8170f32159c39b4fdf922a25fc4e69249141d392e0d983231f5a392c0db8fdea277070426550cba19605b4263512b83ea23aa885c4d10a69434e4ff83471201432e239841b0985424614c833ca11716642f550498a923f8c2dc4fdf82f6174c20f84c89f9327fc48089bb245249227c6c6a32295159e15785490acd399e34d8317243a0c6c17481eb2575271e4e38560981307d460448e18932238254fc32302a6392a54dd2e50dcd10362cf840d0ba929d62cf85a11361271e2a48fc88feb16a43fa47f7895a112426547f58bba399a341c59f08c23f7c2ea45738bba413a16dc5dd1f4d0aee1c4905284a3113c22480c8836709440d982bb138e2a7c2b982db24261a0653a847f21150b6e15d89c704a215cc3fb87f505b616240d98a9f058e26f42cd82c112da41240838471242611e62c4931085b7094415d81b3138e2a7c2ca8a89064629d42d985950dae1b546e882db1f1a176216dcdd1153a082c7fb8a9b0d021a3c2ca858d08c2441423c85d921a614c419586cf062a0b6c5a08683137915ce15d8251138e42442c482c10ae625b2848c2bb04a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3d728c2c0df01b20fba8adc5ad06050b5616a83f51bca15dc8ad42d587ea126416a51718b4a4c12725ceb31c95453616185a5041e2a84281913d8d16191a565c4d115951cae154872aa1bb07d481050c58546427a85ec23d1c6542ee57b83cb19693c6e0088f1aa173011c04f508d83f24952841c4d520db14f41d184f2a0d314fc27a5063874611aa82ac19b2119414616591f4a057323485c8afc991b3234115822919453236646822d19bd3eae1138b0a998b32d42178cc498e7034c6394f41804e007c00c801106464af278fc1db1eb51bc607781850de13bd601f91ce9d1301247cd4b83809e11aa4e3c4612055175e2eb8e89170513ee29e84fa8baf05845c1456d8b02271a2b5c56b0d6614d48c2856d0bdd15ae37e86ed0ad6175a755c43307813a7685d906c9d17130c07484c697072e0c0ad8b789d13057c6274e6383e207d44bc48a19142248c0f888bc914307e40fa88a09cab010c9354e11a0a203226f3c02f00cd370601083aa9b4b00ac0424da3886a3c0422b4d9981e6048a6c7ce211eb53546193817a9a1703dc0ab4cff850a186a67acf410295120e23a848299030f4c1dd437186e210ac1d94c7f8056019a62fc0b1018a115a622c5e1029a131c0a2846d060a303e0cf909697f3003c01283aa978b37f42654bbd99ce0b7c6a84b4b808608241028b358a7e13ca573c5dd09950a7626a8eaa83c7078c14e821c887310e41bd83c2959f447415890bc959b2b9c80584f8902f0a9411147fb855215a23f7c591159d1f262a48f8d20410d7e2a58fb50f921a8c19586c320d10cde2b0906309c106e60dc833706bd1f2688e8e9b1f691e8618281bf06bd1d4624d867a8e7f163425091188e57134435386b30ff6138a37ac54921060d941548de68c17453429a45b780a23f9a2bec4171f5514c62c79022896f08ec0d944b5831e01ec0748e8a8967079c11042ef83ca0f0c97e802705de088223bc0e500ba068477a445d80fa0a7406443b188560dc41d842dd87a63ca20ebc0fd21fd0546016860a80a707e467a401b873e14fc82a4017802e030405e84ab00c6018402f801b0b1a165402985b90daa37440a88ea71b32342c6228bc5159a0a3c23b8bf901de063409081d71e3d054600d8053002e12da029c01b0b2a1cac00b805f00ba11f43e48145092e068c2da845d0969006e395801700be017416e9171028a068c3f784971cad005e00d872b05ba005c3a687dd0f92125c029876f0b2a041c59d405380c2017c029815106560b1c18141519cc61bfc34e8119060a1c2c3c381a90969014e030805f18820be200bc2dd22e2030405e84ab002e014c3f780c1017a12ac0a884610e56167c16e8107023212cc3be82c32076191c6e8868d0afa17546e08531102d0546031805f02a230ba259c2dd018202f4255872b027e0c1486e84b3190105466b984751ac5014e00b8b350b3e1cac083806108fa342c114913c802f167c16e872b00c21d7c3a8847d08c2342c2db873d002e046438240178e5602f400b815902ae46d470891890e7d006e16e801b00a61cac37a847d0f0e014c72a8e110e56006c37a847d00be01743a6870b028a06a40a88107234e1f542d6876e8deb014c2c0872b0dea3df486e46f580a6006c72a8e1109671f7406080bd00c6017c2558bff08ea31fa00dc0530036030405e84ab05ba1cac37a858100c6018402f8d991a16311474e86ff0d3a12cc7be871a8deb0b743cc46e3893a19ea108c323062d014e37a8c0f0037030405e84ab0b0202bc031806100be0174029801b002e002c37183c51cbe342c6228b4b1b323df41fe809902ae368c5de8c5f00ee0dc4215802b019a062403385f10cda07dc30183b304223a22371c72b0b2604342d987a10dbe125c3714c3b821a1e7237ac6f5181e1cac23e87c9092e05443ea85ad0ede0b0c6d28f04959b018402f8d0b05be31120a8c10d0f3a160406080af00c6017472f8151021a1e741c3839f159a1f4237acc0f0e561d3423e80c1017a12ac6c7806100c633fc02f8c3b0dea358c16f83050e79363e395874d018202f42558c0f08fa0184685859317f21d6c2d6873d0b6e11dc02f8c4497f313fc6c745b78dea0b7c2db8bf8981f303c16e875e9d3b164c2ec85d505be13fc3be85ad1021303e16e80c1017a303c74e84ab24513a76607810d0f5e16442c0872b00c2017c02e81491cbe041c3e290c523f61df417c832b1d3947ee16f903b23f6191a862cc0f018202f402f90c4981f04343d78c0f0b02491c91680c1015e018c02e8e5f08b20fba923c7dd0b020304057806300c2397c22c8cfb08ea340a916c10d0f5e48b4182877ca45b160406080bd015e002c00c820f1022148472f84ab1012082422c81f91981303e2c080c1015e018c030805f00ba002c00c8e5f08b20fa45728c0f073e08a41048c069d3b164c24e8e9ca453018467742ff80c2017c2c3857f05fd488658084ff16491fee98a81ef046609d239bc4d500c6018439b472b8ff61caa8a3c4cf0df21bec37e86a30d4a17b48a3521f8a7e366c27c521b855a379a3fdd2710ff548562d6851ca2f70e7c82a513f8bbe44fa3ffc0330ffd3d3e04a8f4e9d6b14f475a44bb834212ea044c0d10111441e2ee91069eaf033c7ab51758a7e45d273dc59122f5373e2d58dce9597164456545e780b239ea02bc0570bcd) (ReplayFast.packedGroup 6 0x1a942828947075e4732282d11912fe16a44bd90c10df61a942a58557212e257c2d589270b26083c8a3850512ee149462584751b654cc60e08ae6a65f16ac2d49153159e25ea8a3c54b228e4302994cdcf0261425e88c897f2652067c7dbcdcf1e5f425c797846c96df17841938fb716dd4cb61c8846aa64b0bec17e915505e53f8e7f185b4a233163488c8eaf0dba17b487293250ad14cae26a8eb4a64b0cac15889370bc24c940e3883d093625a2994d3290bba25fc2ca85e1126e0ac48195329a37624dc2638e538346394a993c2b10ad14c9615482ad06ca0c944584fa78b523e9a991c5411ef14c862918e12a0bf147c82f531f928a24a48898918a63b132c6fe8144a63715242a58aaca63310dc22d4ddd810612846ee825498730ab461c4f8d8a923e34842504da09a158219bc54b066d18e603a863889231264248530d85460c52984c49f222d471e8e38fb4a5ff07e48e3874a9ddb0ac477652db89d614aa969c49d1f3d4b3e0d48eeea44f07e4906c5910dda172c353864f1de1468e0fe913f8d461924778cef109c5443e191817e9bab37548bb5101892e443a40bc50b102d2d4e2168b5286ff0dfc71650e181b6027274dd25f1d3642127bac5e11ee9436e2a4931482a303c40a84fff818a3ffa7fac0ad016e07327f7c04723453f7607b8fcd831e055a7c7c0db1e27011c04c4f0786fe0efa61cc54b1872436a6f9c5911be53a962d585c69d330ca40bc4e8189421b32711c32104e93816986856299f310a4212837508052e865a0915a972b33e418a4b5596aa2ea45ca82451741379e2e685d106c13246225842898230c7c1b14b718b02162417e4b6f8bc20c9c7c74b6d8a82115a248c3f51f8a124219bc4cf066d0c1e24c83f5060e271a303c0610c0d2dae1268f1305a12da629f84f896cf388c9314b65870e0fcc7a74b63845a0f425b0c54103652d7e2e68b5d8842109c06f8096939315044e44b5b8b0e15fc17d4b59854e3fd25abc32706c92d565aa8d110492328a5aac24b048e32425a9c36f1fb92b1606e825b1fdd19be059821c8c0f076c7e945f583c639dc13d45e583ce087a1eec3dd0a1e157e7e683c0876b0dcc608418b81d6062a02bc057076a2da421a8b6c88ef429412043b5895a2db2179d0a516820c72148c3d91e490756164920d244d062e14d8ea4825f034c033405796d22dbc0978ac500ae2d6c0ea8b5f0506062a0eac3e5018a02c406182b91e86116c7888c5e83172db40c5819f16a5062e0cd8b5503422d8c02b8b5b05be062c740805716b604bc5628e8f16b207441f280c30426089c27e8b6116be43847a1913f0a5904be097931916c504be0ea812f16a5075602b8b5b03aa062c98d8b5483ab015c5ad82df0302031406186171c5617a4114822b16b22d7c5b08f471c0a095c5ab8b5d01a601d40ea8d7b052213f47018b70825f067c5b6405780ae2d4c967812e80af0bcc02b812e869f186433883b485e7030c10e8011016204bc03692db1d062d9c061821d002202c4097806d078a088c27e818116e210bc5b58475076a19bc71581232636179202bc2f316de142c2878b7116ce0b649698b5701862da423b8b6300ae035c5b08f0716bd0bce05880c3043e0044984412f81862b14097900504462d6411692ff16be2d4c1a78f4316d104be5b78ac500aa060405880c309fa142c287850d16e22d9c217855f16a606740cb819116c62d545ab829300e6034c7a9860516ca3a64097821d03c6073c5ae910104860ab415c8b5e825f02f405b821925fe0bcc0978fd316b1157e5b681a1032a157a1a7cac516c208b45af8359069e157e5ab8b6f158a034c5b18181018601542af82d921d2078c1118b5916ba143c2858b6716e210bc30385f51bce0f2c5b5455f96de2b140698b63018a2d842af8b7100ae2d9c28782ee80af0604149842f16da066c5aa85e500e6015a98dc19b16d94c660d08b6ca62f067409853119b8e162a23bc2a3262211dc5b6410185ea04c407f8100a6230034056930996de01b41f28b68a60b061c14286028c0f01d414586069beb0dfc6fa52ff84522d841768b5a9fa70ddc7e952db87ba2dba969c14316c1464621d9190a59f04ec5b050d98a4214fc86c4c1187aa3042966c329011605fa5e4cd8907922d122ebc5d717914ade19092b6a57f2fbc2038b68a577061423a81269d9b0334766500ba01a402c13d50e3893e438a95cccaf19e208a459752b79c66066418a52b38376131a955c59f25b54a9e022806c8fc714f43f152a180f201ec6a847e387463cd23dec7e30f7a125c3dc47e3893212743f14e9d9d3a43ea94fc3f525fe12328d6c07900fa17342e7827aa1270c7c86550378b1e424a626c5411be12f3624f91ac978f40dc5e34b81970231340af8bcc87db14fc1f6529d80fa01ec1638e32a52702ec05c855b22894a460ae81aea5170af413952818a92486a93dc53d09e549be1d18d9b1d6949ae250867aa41f483c24f849b13ed499e72f839908ca4602932c1bf247704647de4c13a476304c546511f8a7e0ea488f524984f6037404c524789b2080475a5235a46a224424d8a8ca45b14fc1d18095230204648695229893e19ea6f0cde11f6947ee7738514824b03bc09251f592da07d4456490383f207c44814ef18af20b421d8cef10761473e0e384c69c3b38742705189883a)) (q (ReplayFast.packedGroup 6 0x1e643bc854b0eca34aa3ccc781017e02f419e80af057a0cb43cc4b07984e34ec23a8d4a8f330ac468d4795977a30c23c9c20913191e3e71a80168f031e0400b4787845a2c1a3c0c7870f021e642ca87950b651e063c080c1017e1fd43c9855d0b3a152c3c78db28f0f1e1c61f87988f0f1e1c2cf85b50f2b1b546e8927f0f2930fe3c38781018202fc3fa87930aba152c2cf806300be1e3c6cf847518951e3e29291470f1d0cee08c81448387070c19d4c338b32166c3b74c1580ba3b3a5ffc53d074639825fec525073e4ab42e04bc78b5637325c3d30725b2158a5c0c0e1254e11ca4b4c5811cd903e607c846912d12dee26c81db09e92dde48191f48a0f141c5e34b4b9696057c0ae8bd09697015c0ad8b868cdf14cc6904507970205840ad8b768257010c0ed812b00da02cc05a90050a0e0f7478e93328a0f010c095806d0a0e02d477145078256010c03680b3200a01740ed866f2522141c2d680ad058e4c42093c475239e049a0c6c185031a31f256dc07100ee2dea1c0c0731d210d9e21d8380825704ac02181db1d0e0d9a1a7c34f02450d9e56d81410256076c10f80c701860f9409e8367095a13121b3c4ab1ad904ae56d81410256047c8f081db266a426472883668ad715242b54adba3c211ca314c32106290a8e03a807100ee2e7a0d8c4751a6d04ae8f081db03620a8c99981db0086017484c821f0256082405c8f8116950a8e0d891e103b60a8c84c8e510c5205041b346298362076c8f08d9b16950d9e8cf8b4a85474cd40d8c1b103b64cbc10f82a3095e0cc606380c309490a8e0ed8043265e39441988209040a14fc86681b1095e087c061900d15b601ac1f291e105460cfc2f18367039a0ca40ba827886cf307c6c0834117fd0a8e0ed8e3b043e02e484c804300ba0d9c18282a308d50d9e61f852906ce4c6c624436788fa371c83189eb13e641d44ef433183b64cbc10f80b921324784021805d026a0cc20d8c1db265e087c05c909923c2010c02e8c1503620cc60958675005106c6997909903b60b647288adb07ca2ff460f8c431866035c0c381b10c520d9c1984c43868230ca5fec3e5185a050c5fe4c2b80760e3a60bc03b06da0e3a60ac1db265e38ec728900d15b60f741f2813d026a05046158bfb00b6305c6218c1f182a30cc21780d700ea061c67f4c1798520d0460b532f80864cba99ad1e103b64cce021820909aa2d2a082c58502094cbe0ed8e86a58315046484121830a0482948c1db1ba6082291dcd1f08ea305a8f0c04303b60e7c10451cf885e0d3a8ddc04304114626002838ea2633d0c0639130832b132c0ca84c2a2c316d436b820b1fc6091429b5153809208225cacb95063943ce03e90f2a27702c4062845a8cdf19bc036513181d6116a88ec5cd22753ace759823086f30de488e512d8b06161c28a5101812a15048c050d186fe1472851d0630b0a3ad267cc5d119f1425e15891e0a0c3166c5f550518b1a43427f9c37308d537060068dc0899b13341c38b689fbb0e1c0f78b689faf0c340a34fab8b620c32151cb71054622c2082c10511f9311e0fc8c469f4f09cc806902a907725b441d81a912653e3e147828b19a103fe07f93169f0f044c08d80289ea304ac828495f8306257a783c2831fad3ba60c28126938f12644e34ea5845a3eaa622c1cb1889023626f808c9cb717848dd4da58bbe3e9a6ccc5e1239d36161848ea4856b03ac15a4c7f80f23ba2639c0d518e515f60668c7e88bb10c42be41b980c21172010c30503710056010801497931774896417382e63e3a59cc16d1fb92aee06f918895730c8c8b0497f8b224b024bdc5a9226100560068014881f127420749779c3e0eec21240db81b63d724b8c58d0b2225aa4b4c04d1cb5257e067929092a70a5c7f94947831236621a9c2471b490d361a683530ba524de1508f70916316047a846ff8dfe2f241e583c716711bfe6c98d85079a2cfa34cc5dd098517be2bf85871e0d12e629e844b07361082258c2a304450b6e4af82db12e212c44bf847d20c24bdc49b44b1a66612e42e686ff05b625c499c88b10bde34344a384b10d320e8c33d84531575251e2e6917a8bdf4ce44bd85570a96430456085ee91630b6c4b886ff212e3e1a25cc2db097222c4229894712be25c437f8ab9220225a2458c2db12e212e44a9849d20c224dc458932f0b8122c683089370a4a25dc158858f1f3d20f68758f7c89730b6c4b8915305b620f485189770b1e1bfc4b89061126e19ec34c86c3097237140d1923b1161438e62681b2a14720f4753c3a3246520f641e9061126e0b6c4b881a90dfe0ac487146ff92be0b6c4b8933308f6251c4b482db12e2418449b8ea70df21bfc34e90a3035220f499a9232a6670b6c4b89153892e25a2830d061268225fa830c95f0b3e0c2c99989471c2a41848a9534185b625c44b4849705b625c4803895ea67f16a48a290af21be0a94874533d893e1b3299dc3f11db60fba830c52320c14ce616d84a2a2a714944bd914712ed3a9e8608ea712f6454c99bc30926414cd61cf9096a667177c99986ff21823e9c4bd533385b625c423d869d0962127c7e1883ca39b06a474e4927a01a0c52282c21903d90b6e88c897f05b6373c49342db8a0a44644bf82db068e24da84bd20712ed141688c897f0b2616ac2d4892712be25ec860854b0df6) (ReplayFast.packedGroup 6 0x3e023bbc00b25791dbe0058e10896b002c25a476d80162ae2379c00b0de51da60058fe68ecb002c53a425180160942165c00b05951d7e00591688eb7002c94d475780164a923a6c00b24b91d260058c208e8b002c83e460f8016183a39ec00b1fb11cde0058fa48e67002c798472b80163bda064c00b019100a600580288e4f002c6e3472184161ab238dc1a921651c1e1fa90368c974c8c0464635801602547de90cf1e9e12d40be45eb83f2133c16191c922810bfe7f588d8821b150404a827a818317b43958562817f037c22b40bd8d86450a057c52d09e9018e00580790052371c733405f81ce445200bc0eb1dcd002e00580bd0616017c00b4061820e2faa02ec5e103960d8a005c00b22ee002c61d800b0b32005c05e805d00be31141828107021a1d1459d87688017002c00b4019841e2baa005c0bd0bd60c142f580bd0bc2018402e800b003202bc19285d30a7e018c3c940af817e02bc030805d0016006415c82051319018e17f80c1017e018c030805d04d2156c95c92150a5117ae2f5877d0c6a1c1c32587770efa1cf438d81f92101192e05e83270bc202fc057800b0032174c29f853d05721c8404d877b04820ab48c387090d721de42908b548c6b17ac32586350efa02f419285e10e7a42342e9853f0eed18d631a805e8c97192c7ba80bc8e37423c05e464b8c96072c05e471597b22b541148bd48c97174405f80af057217ac05e85e106d218d43be87210c9614f43bd8c3312961dda325c77d0e7e1db231ac305017917ae05e85e10396423c82781070232396c2f58f630dae1b543248dd124be40ec99c45eb8ebe1f143b2871a80bf02f402f805d0396052a2a9c229181511e67828e4286f3151c8a141d98a7e37c205ec019001602f40ec83790412154c18480bf015e018402e82bd0a5240aa1bcc6350bd6154c2c98781056216d436e85ed06f23eec3ea43798c6a17ac2c987810b6a1b8433286d70c9211e42bf855300be01741bc875b2166068c0a2810705ae07bc0f88733073e2da231ac0bd03b2154c18488110fba0de62a98781017e02bc15882bd06f117ae23c81d90f02018402f82b10c6a192432e85ea8c6b18d43258553017a076418488110f02018402f82c106061c461958ace8c9711e405e81d9061218d43af82d3020e3e5231ac55303b21e0402f805d0c961d6c15886350e221b5c37086652166068c3248ec105a51c462da85990fa91c262cb87108c971e0415891bd0dc2199423c81d900c2017c2f5c34306560c0c2c48e6c8aa711e40ec85ad0aa614848584553817a07642a983090f02192c40482b10bd616643e8464b8f020ac405e81d90aa60c243c0864b0ebe07e41a1913f0cb9192e3c08553211a422c3a6455380c2076402f864a88f302f40ec8309021a018c030805f0e8a11e40fc87a70aa616b426a851d0a8a3754325c32b058e456a2a9c0bd03b20c248bb874508f214b408681f90f4e07c4393853f03de1e04030805f00ba3a9483490df0b0e15fc3d583030b2e48e223cc0bd03b21d141849177021a11e432587ab237a165c36b86dd0c921ac416885790aa6140438485028aa7154c3d64709821a1eac3ca91768c9704342d690b1211a1e9a23cc781017a07643a2830922ee043429682b10b5a18d4168864f0dc211e42da463580c2017c16085750ff10766325810d03b21ebc3b48745021a1e0400580190f3a1c240f78209236e1cdc32687ab0c6a0ac46da4709821a1e0405f80af00c6018402f82bd05621c540fc87a70e6e1c243d5471580c2017c6018f2305be320a388c5471fc5192e325871100c6017482d47118c9602f4292830c8c97192c38a80bd061a15cc00b470585864182325c76f0e2a017402f8145020e192c388858f0f020ac42b486c30c9240ec382874909423e7a388c7110eae1efc3b2c2c30942393a38ac0bd0eca1dbc05e813f0fd23e543c787150f82200c25092270eb51e3e3b780bd027e068c3f48f9508e60e1c3c7865d0d46435c38887570f7e1e6e25091e48f1f42cc3c0476f80be017408c81450382005a3b2c30d0a46430a385c329012a150413e4709841e302c66c847519b9192e325830d0179192e00b87f50ef21dbc05f80af057a1d941bcc0c1017e018c02f854b0aba2c1a0eccfab017b076405e80af00be017460a814b023207320ecc78106f21634325806100be01740a581a30382076438482f911620cac72f870b068a30a43d9470983b21d3402e805f029630540d181070f02469c3b741d980ba017c0a581c103b21e3c3848d728f1f017c617470980c611d46b18f391abd0de63c7805f00ba052c0d187dd0f1e1e0438483790ef91e5627f8d8686f3018402f82f923860cac1bc88108e131e0405f80bd05b20cb419e87948c971e04086806100be192c17c88b106562ef438487a7034611b40838745068a197432481f905ad1c263c7864b177a017c03082f9065622c48bb858d182a068c08687810232418c384879b068a30a6935865c977b017c02e814a8c9704343b4878100be01745de832b0292052c3a281070346192a5dec10d0f3a1e04196879580be1e5461484751aa51e3e030805f0f1e22c417f91e88f1f2ef43c78781021a30c461fd1630dfa17b48144c318a921eb23cac06300c2017c3ca4bbd8f1e46ca3ccc5a90b891e3e3c78523017e03042ae80af057a))) (q (q (ReplayFast.packedGroup 6 0x412e23089d2a00719242369003020e49ac81d882ea07b19244948851236e1e6c0f790a3139d400e2369063020e40ec4954fd788720fa27d2c32111dd216e0f5885b0b3627940838473070e3fa44f789d71f4a11fc90549e58b3616d436b86490b1a279242dc59b0b6a1b5c324858d10b6041c4f2c67b207620bc24d892e90b716d436b87e908e60e1c7f4893310b61e6c4f24f998c1207ec749913691df0b3411e831b256e342a0f5c1eb0f8a23ba7c2c92d24c6231a3e2c3230f8923be0f581190b6236ec76788ef1f0a11fc0604f858b3604642d88dbb1d9e16cc36b86a30c92429a767c1c1065205fc0478fbd21123df26ddc1c11fae3f2c0bc81770b9e413c26384cb033e400c00781308f8b070408c8f9502f211cc7e583a92532452a0f5c59b03d636ec825903c83d707ac2cd85b302321f147c2926f03de3b3a7c2c9e30db2163490189f68f8b166c2d986df0d3a04643e2926f03de465c7cc892e8f8b166c90b920a83d7166c2d986d7041619243518f850f8a275450084d1210a40846f1838703de278c0f5908a8f8b1f142cd920b092e27e23e2c59b0f8a482c24b892e9f0b3e14825d233070e1a8c3479085260636044f28a0113de412c4fc4eb789c23adc82848ef925a231c47789eea1af1c9c2c4907d047a08348b68628a1a3498c4864f2383f246da2edc5b90db2163441692a91e4613440fc85daa19b0ab446350c38e16017c0864115823a04543bc50b1841e24d23b4d0cf0ed22722857c49f2551429e85388cd24c624ca853d021211f07e40fa88a2903f163433d8f23103e3fac416508b926246e4465508183de0e1c0f5482d905a4cf4490507d8e4e08f48534f3182c63b0a437cf3110dd41c61df8adb86fa11aa0e1c32503850e562ce914686a703341a942f189ae0e520cec07315b503fe17880fe8203067408050678a3e4cfa830c0d72609416e24c929e85ab126416a4777a5461dda7a7c9c51fd623020f5c10d03d63d3a3e2c5b90dae192435184d10f8a42124a6c49b129940be2c087ae8127004c049804f23013fce52f88769fcf10dc22b4fe388d2162a7eccdcb1f593f4e22d84229f5f125c24f88849f57212c24d89b49f4b216c24d89f8903f207c24f88ba9f0f297c444849910ed297e24d84a114ad224692988910942297a270c58d0d9a3ae434f85710b32166c27089aa9d33046474c4f818e4e3df27b7c2331c653d462e685cf04e9393608c85e11c9a37f462242bf84ce0afa784c14b1e124c5a439c87314a712845294ebb8bc23aea6a5c53d1a953cc624b88709e4726f424f884a9e13053407a814a9def16242c1909f22593b9e3938ee388da4cb43d34ecfa32e24c2760cec1093e12844d04ec1908612744244891a4a6224250bca35093a285a752c499093a2a2a6a9cd5304e923660f888d691ab235424c88d89d3f24ec24c893e9d23284c3734e8d9e021322743cabb08d5267e250849b133d21ce442849910e5294e24d8a529cdb0e5c3b24395872a49ea6ead00d1ba9399e26a90af06e649da6dac3971b691d6624e87589cc317846f74e3d858e3fda610c727184138461cf8e0da47a13da6fbc0c70785375610f829704e9373614b8f469b8f02cc06384589b6b13541d4877a8437086c2ad4d9b9e9a4c626ccc49b094229526c0c39f2465249e2e789269aa746c413c4d4b87463ebc8314d37816a03140e640ed87ea41c204fc09f01d9346e19391de8bcb2dc42f24041828e052c020916e99ff48c451b4c7d968231825d0c2c7066606cc5d04c49809605fa621c2c706662e868da8fc122aa2e823bdc7270ef530ee1d083f118670104239439d88020e740499180986330a4236846b07261e9a614c4650e4e1e9c1d2847289b713742c284db18431e9c2364c1588ca3fca608c27522a609e25c1cb8308d92ef62ca84971c792dbe219837e819306840644b59858e0ccc8ab91b491bb0464887481186663042060c0c115723abc36e85ed21ea23747f582da90132044404886095d70aa481940c195d63abc36e85ed0dae2ae4060831f0b1a19ec5ac854111fa21a424f8df7146d2d6687a8b57943212844344b3b85863a7a575ceaf0dba17b436b8ab90182163433d8aeb21ea28dc24b8a2e95e728dc24e8a1895d70c7c0e385e10dea423488c4ab99d5e1b742f690f5147929d624d89d28183030453a927113b529d675786d51427374487d40c1932e29d442089191d5e411c7f586dd094222d44c7832114261504060899a94eb265c4c989191d5e411c92a8feb0dba12640f788b50bda263c3859067142715244cd4953865202540bd494b8bc2071c5ab48fd8a9203023cac1c7205e1e546cc4303a2aa0c0a458c49f1d71218e35086ab26292176393846c9023126c2508a129013126442e48039082127c4ca47f99082126c4c947ef8fde128424f8a148fdf218c24e885c8fbb02cc70647d59f36132a3e8c5911bd11f068db903b03de041c3e047c5870e3dbc3f747c19f7a470438547bf946a125c516410d865204323d9cf0904e91ebe2c2858921a103762cc8eb8813b037404e40f9865637ca005c00b01f119ae005866a8f5b002c8794105801604123d5c00b12a51e9e0058f868f3b002c7a8479580162dba3c9c00b11f91e3e0058e8c8f03002c7e945b7801616da0c5c00b03151df60058b588ef7002c57947798016) (ReplayFast.packedGroup 6 0xaa475183649b4707ac75d8da31cb53fce2da86d70c9244b475c486d90da11fc404486190c211fc43d4ecf8dae163493548e39d9e19ea3e6c5b30db2482c40487cd1fe6238c8e5886c8f9b163425092030f9a221c2a388889283250424092b4a28f42547a582729283256423f8940832305340a481910261450695380e1028d44b6421903b1179085680682150f650c0e18190a4a233174c0bf81c10bc5445680692de90e716544398eb8a1e706ec959819f263943865408a931556271c53250d3a1a6162a86bc07d00f202b405c928aa02f1fa480b8726a1a707b439350d19b8e3d0a723d0e11c8e132a5e2c1431789429e12e894a96072c245818227162d234e15888d290c7218c810509f89a21a44349869f0d664084900853a857f012415f48d3855a234a840d0811116126443c50818942126c52c41058b0e0412826c2b1259d2086857920b093a20827d7c46d1f2a16140574a479f5e291a824c89f093e2a9281ec25108493f5e1fa856e8d171a2c3734e258ae23892210cfd70841407e8e989f6a0130c6c0cc8d0a8483030c12081989fa7290c50d83f514613dbe18a833d03330c540cc831a844b031c1124a0588da16045024e299c5244da7b0d18f084d3d3e063917e9e9336ac6c683c71b2d3c2692482749e0317742e24ecf8936294624f8a509c4b163c7124eb787860fa26a8d31b1af10d761ae8d509d4b224482491fc9a8f01e403f80ad01763f4a337c66f20c9115e075843508ad343e14b909e969b020c12a435786ae2d32569d2bf17cd2b46568822715a533766d58d8d079a2d2259ccb391a16317c26547998bbe1e62645c013077d1e1e3c38d4715f208ac64f478799ba1e1c645461b819e186a586cc8517320924668466f8cde08ac586466f9a1e19bc69543639e120d8a74bc257258d2cf6016802b00ad0d5e1ab8b3c9b3310d42634a5d81d63d2252ac549209911be2c4846e93cb01fc21149af81d21162436ca45093621b2335c66b24dd26268048f9b129b3c0426248fd9d4a295424b8a5c91c7366443a44398872220e24e84990942220a21cc43910de42bc24d8a508cd71f8c1d1853d21a64604024866b248e025c05a80df0806391245ec9e509422532447c88f09421264411488f9042126c47148539d2e278424d8852903f046476747138e26126c3f345db8936126443843f7911e126c545436f9ec24c541b7842d07ed12e6385906f219e27240ee807d00a20dd43b641eb83d612e42ed884d0b1a3abc36c86cd093626e23cdc49f208d176e2ed87c5097207ac2ed85b10f363d3c16d45db83d612e44e0898b135e11f497b44b9903e07ac2ed87c50b6212e442190468a1b45d4100823d0a1a07b2421c99f10861264423481f91fa207c0f58fab03d6176c47e89ab0b3216d436e85ed131216c43cd8dc51179297e2a4860a91fb07ac47e8eaf0dae1a8c450902091fb16547f4838708e611ac2c48465082d20a62a088fc903f07ac75c85991d6e24722edd047105207ac52f85db208e20a40f585b90b1a207c0d9882da03e127c24b8846903f1f8c1d186d70c921b64923922d11d21e9c08384d71d6a07bc16b882c8bb7411c41481eb14be176c0f585b90dae1b640d9881e8bb7411c41481eb0bb6297e52f8f6f203f212424d89b29edf125c24f884714bf4c0c6dc45db8bb616547b7921891d340f490f4877a50e3ae2414c1eb0ca3411c270d28f24d907ae27081eb0b360b6c2da82c317d61b5c0838649236e07bc93781eb2062166c2da86d90ca213842c687c514be21da328c1eb0ca20b6c2cd85b50dae19248db81ef05862fac08384e1036640c4937889089c3166c32881eb05b60b0c5f5810711d220a444b847309c22a42414c2c30b362fac0838feb105211cc47f84e1870e126c27048e98b3616d436b86490db243442c68feb011a23a490188fe93cf01f403c901e8ca307ac4f3859b0b6a1b5432882db05862fac083919d03de11b423983a50b120c8486590d6a0a3166c2da86d70c923c8a4f3c59b0b6a07ac4f386d90b1a21dc52f903090ef21dc9018888a007128481849e783d6166c4f385b50dae1b84324866520061f0416d5003a0a21f14801905183d6304c81849e783d627cc4f38a030f8a07ac4f989e71406400e2d8879a93cf07ac2cd847d0b661b7c34e92952006279a827d26f0746491c81ec2030cd5400e0f5859b0b661b5c32482db20660aa48d7870a9f3301f403c827a9f0b07bc8ce4f6f8b6a1b5c10586a31edd06f60de92cc9edf13447f4908120413a5e250849910ad36ee1608f6e9923127475c4a479512126c44644b98a7a428c84587c507460c347388dbb08e507ae0f5859b0b6a1b546e892e2887310e4240847f148d10e6508847d14290e6e29e9159073612e42258c9108723a4c1f44b278b6214b2586cb27166214cc5864dbb9f3246024f2c833093220da477c52d22e9216e29f85e31be11e6e08c8dbb1d9d105e08c8321219623bc3d341eb90b607ac2d8830d13ca166c2c685b50dae1b64324903d0f363ae48018465082e11fc7c24417856e3494827853d074611cc8c08e97082e35aa827d04f055a126c464479b93ca166c2da86d7207a422c828847f125a21543cd89dea1171f8c844d2471852418a828c59b0b6a1b6436b858d255e413c935849b13c1413e429920310ad27967ca810713c9)) (q (ReplayFast.packedGroup 6 0x220c4374635865218d2282c4dd0a09176e24b85da91eb25a45fe45eb8b1e38721cec0130739018e0238062870316442f5418983120e0209ec13d170123be23e88a891cf0ab46ee47fb88c2416a057c0af0e7e02748468eaf0dbe1a746c38549153a0d965318a7f08fa4a52057c5e11d5e1b742f680af064a072c872832b0ff60d92471c5e1213a0ccc8538fc090230c1440848a7a0aa12aa39fceaf0dba17b487a82da8b7308cc86d43d19c4a3ae2057c5b9211a16542dc90351d5e1b642c688a7015e409c45640af815e0f422dcc5b90e7e22462d6886d98fa3f0239fc5b9013a1cfc436809d1d5e1b5c31f80af10c225444a0896c90db02742dc873f1d5e1b5c31f85951d7247bc430c1f11f8208cc127473f9d5e1b742f69279121516e604e873f10c216e475786d70d46414c1c38feb246647c49034861813a1cfc2dc8861211a229a430c09d0e7e16e42ca8c9116ee495445645b99d5e1b5c32488610b72239a430ceaf0dae19242ca8c9116ee25b48db89bc8f2b0ab42b4473f815e1cfc75786d70d4602744399053070e165423981071fe51cfe057809d07a2239c057873f104d194615682548b73254493189a288af37f4209c14108e50f468469047103a128445340af82321e546228ef50282461a04ec09d015e0f4420990d7087313545b48397223e1dec575441387a21fbc20990470b7210e408c81c1064611cc3d584568b7306cc328445788720c8c3e6443990da165422b85b48827027405783d109aa16e436e85ed0b5a0b1c7e784652552104c27c85cd0ba221840d9843890c311cc08c811b1672214c44785950eae0abc91c441387523f8c209832303661f360e0898902fd1ebe05a8f4d0f5d0f463e68d8107a11f362d887cd015e0f4443081b28f9b0f442d887cc90c3005443883a9072e23bc3b247cd8382046423983a9221e262429f8fae842b08546ea47ab822e31222b6cd990995115e2c686d91d9e480c43043d1815e16542da86dd0bda0f441cf846b0b0a2da475c841388ae223a1e8c3d10b2a15b491f84128adb16542da86dd0bda43d48238b57094211fc43f4413949a11fc50c43d1815e16e436e85ed07a20e7c23585850b2a2da4905841308af371442943d18b2a1f321acd17919fd0d462558efb11e90d365848b0315e904562c2811508e102be04e8333004202741cf8e0d07a20c14057834d0b9a3e542358b710ba23ac21a6c9a109f10ace7e091b5201a2b32057cde71fbe11aa010c021069a238c010c021013a16c4057853f064a0acc8b98f5d1122402c296833320d20c145ad40af88ae02bc01085e1013a404452e8ee50986132c3d5835106b20be42b6813308d90086010834d11c702741828119037e346c77a814c804302742d880210a7e0c9413a827d11c6437c03e84d516c64362010c09d0b620082057c651208d00860108305058e46d40578dcb1f9d115e5c8834d1722115c0d94aeb8a0a36d2448c53f064a09ec03e84d516d2447c575445788ae22425c8c89108ae0aa42d88ea525512b368aa82f888af396c22b8eba93432b345ad489191220d3404e89a111212d8e0258aeb872e1dea51bce2d0a391dee11e877a92ff1784746489192fe4aa42dc8fbf112125fe4bf809c8a0b0b2428249a183660ccc4a5497f8042396c76f8eba91c7238c2bf852d20d102be18f83332026379c2bf80ae91c73f0411e853f063e0ccc1638dd506051946441886c813b027447187c50ca10d3629f83270699250624e9046869b37c48d68871072e0ea43b2823d04ea0d343bb48e5a23e39b2471cea30b3616d436e85ed1d7243d4609487196d2045490f48498a9228da410d23f05b51fbe1cf83d0813b3a8c04e86679d82411a04ec59b013a0e7c75185b50dae19243f786670b3616d436b864924c6223c75c47ef8b3647c475c466796d216149214413911e4aa21e8c52125890276751809d1b720274751858d0b3616d436b83d1082612043f7867a8827166c2da86d70b1a238c43843d19d46220c818409d813a14fc0f583250b6245cc1d48f0903c60e1c75184530b721b7433984131042263c1e88fe1045a08ac64444138b721b5c333809d0a7e07ac1928ea310423b04209482190423a8c42487ef24c121262d8809d104214fc8b985b90dae1b743398649070e166c8db8b63206520860f5809d064a3a8c8f888211236248448c8dc909021b5c333853f082716c42098fe090433a8c4a0882088270aa420948219d4620842cd91f1109239a449d4849813a3a8c2cd91f103d616c429f85b50dae199c1928aeb082709f413a8081212a078c20992ef205520862cd85b51d4647c404e81eb064a253c36e85ed0dae199c29f85b11fc20aa413e827524f2020484a81e312de104c815838721b10276751882112fe0aa42c6809d09021fbc7cf409d9d46114c410897f013a0aa480188e51176268442481f101062e42472c59b0b6a1b5c324926311c9400e822892090433a8c4108ea3229525fe7519157104225fc472c8e509021fbc81888b491cb209445d900311c925fe7518453055a07c464e48218b721b5c324897f22b62084954515b904a22ec47284a124c1455e2c691f122963e7c15688a5090222b2410cec10b3620824bfc1f124c63b044bf514ba3e24aa2751c1eb0bc2396c75d81cb086a368c1cf846b0b0a13e42ca85d12066) (ReplayFast.packedGroup 6 0x31c76c8306889316142c083b90a46144a183c607070e085c0d1846508be04f41d58f1b00a2087418382430dd21b4c77784488da7128c58e86d3174d1ba637482b1139e24a454d89d28dd30ac4224c4490dd211ec3c346e993be27ac7fa892c8893278c501901713ed0c1e22984a30892350418389510f0e0ac423d8a008d2f1bcc4bd84b7261909ce0c8821708ca16242c281b31a6e1f744bd8b411ede173c78c915119f2085c303813d08a609ca32bc2b1119909ce10382b7094635045a3822d198106460068607042e16242c0854503221a5c13986568d2f11942c48f190b9e11cc1d087271d061ba47ec8777047a06ca32bc1a30542195c34b8347131d1a5e74e89950eb2264232bc9cf13a21d644ea4449932e3a744eb42a18b1e16444a141918c0e085c15086970322163c2c88abf08f6256a150c3c50b121604139d3011d06366c7a6842516c207320c8c3c50322050c2329275042e181c22f845306961bfc28590fd070e308c22482a10d2e11ec2a28e831e9a073419181b302fa09cc0a782330cae254681a8a488d2f0f140c8860708ca49d410b845302860d2c37f8c2321fa15142c489510642064c139814f04661a5c52d8a8905aa2a7234bc607042e11941e2927508a606444a88143069643f437f8c2304e608cc1c385450d2e3da453c419188ce04f40c849518286081c5bb82a08d2f085c1e2845308ca49d430384671d063d3409881cd24660eac022805103220d2c87e850b0aa6112232bcf691c490c1e2c7859112ca0b6c4a8830712b511261508d3f044e340a150d0bb197d085e006860708e6085c2c081bb08ce373c2c485850d2e31447a781e31729085e2c081c103763a946e787f508ca16242c286991902085c6188657018e10dc8ee42178fea3c6c1288449042e25ec0f682a11c66081a81aca7f1e0629b254dc59109322a6a80bc3f5213e37627fac1f90932139c97286a0919b0ab4466476f95e232641e58c9e8c0f003405bc4650b02161447a851f24ee119c2c485c108e61734303829c801b16242c080bb001a23d41bf9292801b02ec05c80b7015a160400687f50bba17142ad902f06121dba006c00d003e3fd481c92330ba2173c78c90171b8140c60708e069a03080c1008028863b1d6c18e4b439a7234045a150278b9a10a280ad08f126607c4466427b84f609f414a8c86a017173c2e682b71d7e183c13d4f458a3e41a271bd3011c6d0d5e66e8f4506ad400e82a84ac81db12640764cf78b2207c467b4ff38a7a44a27f8c5e11e293f562c88cf69ebb046419181c102fd3ad6983913d2075308e78d8fd4980314247f84b099d6a0272581d32b01392b7e7be85810b8d06c60d88c228aa7154c5848c01044e2c0c23a8ade98032bd423a8adc96132c24116822b1801154e7ae84751806154c5704fdf84d20ada264c37f16de13227d7c47515c93ea615890cc83db009c26e81ed1dae25ea7c1c2b71e8603ac7c14ed9818e3b627c1c0c716d93d860f190d504e5064e0c990a4848309040ab921c9ebb2c0c64c4f378b563c02791c42f1ac53bf621b855c89f70e8c27d4d518aae128c6a84ecf88d20fa2628c4431df9170e28f85c2899310fc2644bcb9d6238842354b7d847a141202fc27b00be09f25a5cb4b18a22d2c5be8bca9ca3403472883149d6f11ac1cb87a69d6314fc26c820109f138862c2911f0e4d07a671081e898433084393839708d53a966e58d0b08d93a8e24d8a9285e30bc426c906c8e431c8429b4e8d89a6406a178c2f10f4e2ffa736d0a3013939a62a5927c9ccb17bc73984f2957f128c55f4c298a52328a5b2c2b716c91f3698183230f992d962978ca28dc7163c37144219d261082159c333056616b45ac477ba60648aa305c1f903ea229217dcf8d16ca182a153c54910c506f60fc92fa825b2f1c2d585c70a56136c2e785cd1f5211b4239858908ce1194614812d1cca004410c8f1b05f60a9c3bd8f37037a0af48374e6588ce162439387810096011413e827b00be0532712c1f905b538767b084528bcb16ac2f282f89c1b426c2004de78a92290a6eacf830bb13726551849d14cd36e64e8928313b536669088765074a04742394cff855e4b5a648c5a30a963b824bbce1f12ee109a0f4c1e91e1121be441886e94a30c8c80a486f90de176c528444d816a113475b4c7d8a920b6a624c07d00f209e2614d141029128de11e8f40837b04640de42a7818e0a9c51b47cda46604641d087cc812302448934bfd812244925c8d303103d2e060aa831a96e307ac5b1c6f116c64994378808d16c52da60728e6496c702bc0f786f10b2a27062da86d70d46468427348c1804e44e2426cc291dc51bc637881ea9053112c1cc84c308d611cc265919103f6108a378ceaf109a230419286dd10521bc2426ceaf0dae192416d884d16c63c8c3cd89c096c7230419286f116b717846ed484d909a414416d48c19d5e1b742f690f516ae3abc36b864905b63c8c4604b579d5e1b5c3518feb05b6134481085950a924582412cb57092e126c4124b5791f2127c4114b3b8b362cec4394b3990e607bc92a4aeb8dae2686351902105b51bc643981ef1d5e1b5c35184e7070e1924378920690e7268404e8872959b0e842394a19841e25d22a6c54d0a052686823908d117925a62ca8fe88de311cc083912c83ff07fc06b86f090df))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3945cc8b01005603f4679803700ce05747e4403781fa33cc0728b01006e057467641d78622315a0aec3cd0796339467883b519cd00de0758cd501be2e640728b0101fa33cc2f985fd006e075c0ae42f7a1fe315a0ebc405016a0ffa0aececd0112090c123815d190900de67481d7006e339a0ebc5f10cda03f467980e51602015406f8b9900e203a463580eb19aa10ac1b8906109fa338c7968cee806f33a42f985fd01fa33cc0728b0101be2e640758cd5153e0ed401b8ce482bb24dc66840fd81fa33b201bc2ad006d03f667780cb01d6039406f8b9901d231ac07e8ce5160200ac1e6812f05ee17cc2fe8cd50166075c62b815d06a6021466882431ee1075e2f985fd0be203ac66a828701ca2c0402a80df173201c40748c6b01960ddc830860319c6061460681d702b20d4c1888cd086ef02c405980ad085e10b46738ce907f6094471842f78be617f466a8c850ffe3c345ed815902ba315c07b90ff19dd03f60758cd5050e0394580805501be2e64015807101d231ac0658c8119ce10bc67683cb025e17c4830860319c6060c0c28c57181a263407280e9029a03f407280e9016202b479f80ff05ee1e041bb81e10015196e2c786e685f7134417d45a58b4a0cb42a590c88c7f16ac34d458783f2448a2b2c5150a32110476b453b833e37e226cc2af23c50b160f882ab0d861b2c31f86490cca095455082d71d860b1404344cd8d863712180cdd1250503e607c84cd0602204c84440f98da6283407c89cb065a168452a8aac81f3159498d8301058e38cc0a780f9113a2a5c24d8683150913363cf8aad14ce2a1477c8a96860303e444e86e90da6283407c889d12260aac1808ec303522a8c4be81f10b22204c6ee8a6718621de426c906d073614b2180c97d0b2219ec32e40f98cb606cc369865b01f2178c62640f9955a196c5518a6724660e1c07c8aa90b1e475c18040f98cb6235c53385870a7606cc07c82330f3e2ab454b86ef0cfe0fd496184cd1f25161e32d81b3245a372229dc6d3141a196c0d982b112fa07bc07c82330f3e2ab433d85cb0dce197432786ab06920b5c16881a3020e15e47de91db0a7503e632d81b3245a1b4c32d897d11b228346e480f90b0d236636982b11419161e32d8dc914ce06cc3cf8aad15460c8c18a897d0b0e0b1c37785cb13962a5c33f864f236e0fd47ee8dbc91af196c369914e8cb7196c4be456584662aa43698a0d155a4c6c158856521b5196e19186d3141a204c32d832b152e0cb44e582c7062a235c24c8a671d4e2aa46cc823d0119235e32d832b06461b4c506832d13960b1c18b814f152e1644373868d2446123a32dca970cb6235c5338aad0ad70fd42b548d78cb616443698a0d1fca244c375c5910dd637cc2e581a30552193c7de911b0e15196e46b89130da6283415783430cb637446ea48d791ae299c04a8f5c91af126454b48cd8a821d7c5fe87688da71b4c4e58aad10c716840db485f8ebe27223cfc59112f91de6554919915591c4608386f38e6e31145e284728ca3498c0f8864d0c861942374c49b152d1b4e3698593036e2ab2369cfc10d8f403463046b59a0634fc1158b448aa7154c3c3469792aa07c447546079f6643ba064c43501910e9e8608a66860f0e9c18345c396b21e845628d1a823b047439345678ace398c0fc88b28acf398c48742e18b1a0b82279c1a10e7911262d491e6860f14f43bc8e850ed90b862e591d51d710a962d4852a84e717148f38926849f16a42e142418b420b844708e58842f135428f85a924ee43a406382a51c5a4512010c021127907b60f780ae83230ab41078e4b24c5008610b824103da27442ef8021144606445108591144a49cc50880ed1439090601082411445085e42f80211446152c2c8821711ae49f424d8a1c842f008451181ed13a2085c2ef8241a156289a10bc191144214fc0f68e2f13a107b60108a230a960084511871103da159c4c882c7144a008495582170042288c35985ed2562450c119862911ad07b60f68a250042288c95586b52561085e37e85d483db00849558191144208cc0f690c906560cb44c882c70c5223620f6c23303de0aa412288d70a7e388a010c93d004228840c8c1f90f92289205ed1a3017900860c8851f144e2ee401085450ac1064626a81ed11ae14fc8ba84f303221e7c6da41ed832224f42c885ad0042151415681f12436289c82f89d1058e420c50888e710be0c8c0f68fe51f8e377a0f6c49d1c86287a0c8c0210a8a26440c888d7055a24f493186c70c9906464c881910a3e289c7b186d70c9207b40f791b7127907b60c8851f1606289a0c8c53f13221354010906909e645d40f7893d233a289c2d492cb1ccd063e0fc824f0c82392434f8aa10af21d2a010c18f13a2289449e81911322008481f8a20804326440f68a27127a3e14995802083db177c0c9c5a90a3e17020c8c9d1127a15240c88a2120be361c513419183f2218c1198fc0831f289415892eb144e16a42a482b1127a0cfc2b186c30d821a8c6e8914922c628844c891450a3e0b1c1bf8ed91a9d04b61968fa125c504068c18f32801b085c303800d08ce16242c28581031e0c245e393210b9e04f40968149040e404c0d981011a6e07b4120418f842e003423284670b1216140c882730642064c0a7818f02ae05649198697018e3dbc11e8c310892) (ReplayFast.packedGroup 6 0x336a0c3c42f25763d4c60c4181825e17cc33485f103ee34bc60d9189024101fe1e2813707be0f5469981f70cda151427e83712576307403f837503aa1e9a0a5c1a309fa081c649814b029a2c4401780d3025e08a42f880330cda142c2878d2b1a3e10bc1d983711ea60dac6908d271a3a01fc08d8e2908d21e720aec1a3040e0b642cd830d0b6a324c0a686dd202a041c2f687051b8a22ba091c0390a5e195c15b83e51a4600e429780dd87c6104a01cc11f0cae03f410382b7194634a480a830d05b200e40918181184a03740a0815d17c503761038d290302309465181f303462c7c815814505ce086406e811910e61c4c61840dd81a60b640c380670be207dc06e8ee8830f16b41e283cb1a862dbc69c418185da04ec815415d83e639ec07786d10c2239fc7cf8163021d048e15b865701fa081c65190150692197c36c85b50b3219842f68dc511e100e61038ca300720d2432f86d90b6a165c0ae403985b2048c1038ca30072057648581f112e900e66948b1f02822f8c09d8c250da2184473f80ef040e328c2cb80391eb22ea484a87e91de900e601c81631d71048e0d18d29040e328c032805501a6048c0a28c25020e0614646820d05d240346968d11051605744ba81778b2e40ca0aec1d303e2242c2cb91bd0e122fac36e86390af21ac42a6412385da08a466f411f8cae3f8407ec2b7040e234c2b38b65185239ec07e811f11a63e7c4698123116604d689f90788247234c15b8c93061a048c49c91a320f1048e64f84af05b20f1427e81230936121c34485e912d6468c0c786331af608ba091c1230f9a20fa091d1a30999047e46982070ace2d9407e8e7b1f3e3a8c3e6889881fb081c469856716ca39ec08f86ed01fa17b43ca890e823f1dec44940fd8ace39ec376920d01fa17b46e288b281fb24e49138a0881eb01e403e901116aa1cea079cd911782101c6d340f1930a4c1c4fe40c981660a6c8fd403399de33ac0198dfb18d5021e8718452807700b401bc12f1d424002019c13519d233bc019842b19ce33ac04382dd19c900ce675803319e633b401b815d160200ec6fe8ce4807700cc6798ced006e0f141e38ce7180233c201bc03319e600ec671818719da33bc09a8ce900ee03cc5ed803701e22c0401680d3025e03f42f985f7050a3e3c2fe862719aa1eb4064819b1732315c12d8ceb02b6054437b8ce481e300cc679803b19c633bc0d180f3006e047c09180f11f1e03d43d6412399de33ac02d8ce701e60b741ed86751e49047e67781a301e6033c06b8ceb1732335403c818b01eb067c0a340f1806633cc01d8ce3030e04d467480770c0a17f43018623019203c45cc40c9830e03cc5ed816119d63d5c07a81ad0486335419f82b4806700ec6718187026a33a403b80f317b60a4c0438ce501922e6401980cf19d6047c09180fd80aa03f208fc08719ca33b467783c5023e2c041e58180823f03245cc8ceb01e62f6c067808719ca00ec6718293030e33bc09a8ce900ee0b74673805b0c0a33c42fe8e8f023e3d5a064c08719ca33bc01b8177078a33ac21a86f71576107406441778076338c1498187026a33a403b80f317b603c45808055005a034c07ec615025d03c60438ce519de00dc67584350dee2aec20e83e101930ca45b68e0108a9021e07992448077068c079814d01e62f6c0648ce519de04d46748037007633cc25d8733173201ec203808701e2315a01dc0f317b60324672803b19de068401b8ceb086a1cf466881a3026a33a414680fd0e5601ec03c8c5702ee175c5cc8703080e1b6a07ec13519d233442998ce5006e335467883e51d1e321411b863b0cee3bac5a940c999d6048c6758ced01920f2c07e40c981a603cc5ed802d19de068401b8ceb086a1cf4668812f0be617f40648b9902c202141a9824319aa0a647a340c98be218dc0d08037086a1cf4668813500f21bdc39980c90486419413f823883033ca4673413581e633ac253847282673c6c42e411f848632141258cd501022c3414a8037057103d606b8ef281e700d40798ce7023e303407a8133098a067c73540f581e6339c21981351c5a03cc67380f515b504d60798ce707b233c208fc11f01e6339c07a813503022c0423585810b1237d4675418180ca052a09ac03519de12f467540fb806204ba079c0f519ca33b408c8035095e0f1c23580fb01e6303423a84830d0a07dc4a382f719dd03ce01a80f519ca33b41e38119095e00dc099915518d6315c09a8b010062034c03385f30bee19a4313838d12be101407940f599d606046738ced1bfa2c041e58ceb1bfa2c0408c8abb17320604673857d0bee189c3438ced023200d42578483181a03d40998cef21fe315c4af8c6a8303320467541239bfa2c02079cf13173100d66758035006e33bc21a8458806b00d46739211052233c201ad21119da101401a8ce5078e0db41da8cef088e12940c081a10336067c17c8c57181a03cc23a81230c221864334865907162dc4242403586ee00d20ebc3cb076100d620a8ce9085610742608b990a76016c6768405181a11d46788c6b181a0614067803702963c5c7a58c8519aa00d4044824b0bfe17ec2aa861320c20a044a38ce303ae334233fc3cb08ea0ec61d8857c8a7737ec67743b59e4a339c1e3802108ea30341bbc53b19dd03f66408ce6806f33ac06580eb01be)) (q (ReplayFast.packedGroup 6 0x13849134447a44e059a222c445137a3604736882d03de0b840b344458de24c0c27088768873167c720442b8a9238fc9414377820e0dda1dac49f200d0a9671a82a51e010076011801d18610ece6e5846c856b0ad414e43b185624baa1c7c3af1b25017e2e6805f21690e3684c8f6087170e7c5e5434f859a0d3a07dc3cd01f50de626a8f4486ef1f8c8274371809626221b6c0710c350dae94e843886a70f8c8a342e785ce44521a7c4dd0a190d2675888e8866b177402042b9800a07049198f5d06463a9c3d58988847f071c1998fc111c6252c944823f1e8e25fc15c430d9c9a48ca020ce351b9e2b9c2638e2907ca383c020800f22110c0e0e58ebb1cb62e0c7078e2885f70c146ba42f988a635b217bc3230c963c5406042f18b223a42175c6f921f50ba623e8020856b147c10b8e710a7e4712149c9dd055e237a108c0c104220ba44c782b5133a3abc36c8292856b0bc44208591056a0baa178c5910942411c4ce82eb8a3e492c4cc42e98182164429e8ea705d2147c4cc854b05e222d4175898105620c848b2880320310bc62c887f924f90bae2ef8f0e85d33a9c4ce8eaf0db216443fc86cc84231dac178898f0422210415a8591208e267433d86c305d238d4185911713010ba622985691ade0ac41858980856b12743e289948423263c2c884a10cf619741088107056a411c4ce42b59c2a11e44c0871b132908464c7859109421bb435986cd1c9219ec37c82d71c9e33dc0f782c1116a027429f8321133a08444cd42938b22480c4c942119fee0a744cc40c1852603044cb82111cba275a060c2b50422275c18f82d9018228fc15087a90616369401087371476291c64842b58422275c16c80c11f8628fa108c211132e0ac44838a3c84230a4c6e7821085272ae451f421194660a8416382b50dde0a4c34a82e9035221941088a2b029e3b2401042e985420b7633d865d21650ad6519849714550a4e1958943056237ca147c4d32059059e16d829302ce0a3c72e897282cf059c4b989211f7e3d8a0b3c2930bbe0a440b3896d0a7e38ba0b3c29316c625cc4ac82930bbe0ad44a784d10a92059a15ac2931e1e0a4214dcfc5138d0a4e498829312420ac414cc90705b50a4e16d8549052224c414985631c0a1b0c360832b0416374419082c7062a08cc55a4293856224c208ec11d02f90a460d9829312620c7c14c829112e6177c63e88ad055a0b6c2b186c30d4643744b688f51e2a147c22991f1157a3e7a14cc96f052225cc149893118fa0b6c4568e5d12424c1c35286c524d10a4e63e88ad055a0b6c1488973067e0adc149896f09a60de436286a522e2248414ac30925a10a4e16d88ad18fa30244b6829112e6147c19f82b7055a420c47a84531a850a4616d928111590a3e4ac85991041059e3fd896282cb16443774161851e07f415782550b22059416b816102ce331a0b2c64f0c92172c32e81651d850a3e0fe85910c8219143218e490cc20b5c76181630b950a2e6588d2b045a2cc20fdc399089620a4813924103f62532142ced91d7e03ac7a1860f23fd08e676c8f3c846f0ab40f88eb3154108be0fc91a909cd084e28d9078841b128c6b941f59cd61bfa0f9c32322ca06ca0eac3211c7906b62f081c70dea0b6a0d5cd7f186e2cdc5db8d7d0cfe360a0c7d05709e9061e163830283033abc36b864905ae22f4823415d89a61c84280414b89ae13e2097c23f23fd049e2ac8b7703524052092c567195d048e1ea84448243152417d411fa0da0e8c3f18114819f033c0688c7481530c7c11d8335063102967f482da814719ac1d1853d02364844845809ba302025c8c58b5c80ff2cc41158d2a8073488459840318b222d9a016c54705622e1a002c02d006203f400282ad206615c498584e2806300b400280fd007200c47f0908d11de22b201cc20701fa0014016925511460ac45b287cd103a22ac24d83d080630ac492a88a2805b4054158802d000a07e4003402d81fa1664819400783ea22a2002c0fd1cf6081c15b8657023e00e4294852f09fa0014003830d05b200c4631813f0272050c5ea8c0315e200b423a8c9907aa11ca016c0ef005a0f140928e2b0bee019c05180a51ff60d3c1ec8c98806303f40028657202a439c1a440078cae081c15b8c9318e240541a4865d0cbe192436c85b50aea1664003810705a6256a003c2071926001c5bb87e9245e19ea003c207038202a2002c0390a5e0f1429484fd023e195c07e8207056e048c0ae814b061a01fc5788031025e17c42f9862b0cd2001460182ed026e0bac6418bd5192a0a3c10980071856026a002c3c5025e17cc33485f103ee048495d800519320f541c78c96806300c404dcc9707be327203fd01503e60f140a581a309fa01fc0a282ed05d6026c09782290be62f643348cdb07be0f6466b8c1719b1026e56a8aff1626074414782130c5a19a404d8b1881531fa4439409b878a0f7c1ec8b15182e2c5a03fc07f0196033c06981ab16322b1c5bb80470896026a03fc3c5029604dc27e807f024e06045708b21162e142c95d847515fe185c30c81d10bd219c40548212830304bc11485f103ee06042858d3b2576309a0c0cc0b25763362093c5090a1e2c841148ce080ff0f140a5813709fa01fc5708185024e2c5c1ec8b1880ff04dc1e284fd025e08a42f881f700fe061c0c083d90a1e) (ReplayFast.packedGroup 6 0x60ac80a10006029c039807700ea12bc2ee8001065231348b280bf04c6057462c817102de2f7c637803709960f1401d81af161e18941f0860d1fb6345a05fc5dd189a05cc05f82a282e7057403b8071177601c403b815d065245941308b8f04ba2e8c2ee819d033601c403b8227173607042b684cb037208b40728ac882bb177462680bfa5e24bb434c4001849a000201bc5dd02de2b9c2b680be801f05cc3ea4001a6620aec208815d038211442ee84af02b2131c83b800f02e200041f283e121d900061e292f10002029c03b8071170a00dc564400f88a241dc2e8817f1dea3e6c00785dd098e066c9948144882305742ee882882bb057420882bb864645920aec32322ca19f42ee807100ea125415d8f1503261f5c0ae87850f863dec7c892b082bb01d424c87a30f961fac1d785a30a8e057215dc2bb0f221f4c039807700e201d47bd863d0fca1a3488242bb8bba01cc03b807100ea43c4325863d0d1a0aec3da91050f6d0aee038807521e2190434f849905761e8a24ac4c10e62192c24a44c19e2a125639484990e59124e24986450d963712249c07100ea3dea126c035049a0a9e38e807300ee1fc424d82a70d2a133424942a7903201dc03a86bb0a71093640c824d065601dc03a83330efe1684890424d8ec2130403a824d07da202c0fc82a710310936260894b055201cc03b807100ea1ce40f8824d16d618f42bd868d092a1fc2266c4610fbd130626080350fe201cc03b9103098b206403b8fc4898300d4400444780ee01c403a840f1f1214e2222c50b1c75060e0c18c5c8737137c2d8800486e3025470e90ce86d303ac22985411c390d8e769827c86c300a43ad90bc81af034c06b8b1e86bf47b4104434ba26a0b6a19bca3703650116239804510b90c2e0ed9152860707e43e442ef968e34141158d4084e309c479342b387aa3c9a145c223018e0bba138c43f1e56148c70d417584e205d211bcdc303ca12c43144225877e39cc33a4007844a001c4ad422583f20aca029c34b1ce6337201ac30b073608942c880350bbe17142c08e5d00a60c0c1af8447044a0c0c02980350bbe17142bf85830b02172472e8e0b046e152c1c385910732111419b87591345014e01a854b044a1e642ef85c91cba014c2778361041e00cc40b90d505150d8618f836886bf177c2e48e5d064e06fc1b4836280a700d41b885df0f323974029401d803a2fe2134cecb1fcd07160e29268846f26ac61c81f9116e0c941af42258bbe43da029c2c3041e06440198361064a3ad4029890c82470efc1e08027044900d62ef85c50b0211ac01a839b06e2177c2e487991cba048c29283df040e0e1c11b890b117e08be161822e846f07c46544123806a0c0c1cd85df0b921e6472e8e730a5613bc09189bf146a08dc48241238bbe17243cc852b25b6137c2ef87991ce600d41cd859106e217142c08e5d04d2236c10882c3055a393c969812284d3177c2e484ef006a0e6c2c885c50b021e6472e8269135a23cc11bc2c303e208dc65383cb195509a623d92510dca048e24f8def20c621d201ac5df064a410c2ef85c90f3214ac1d0855702460c946ed90a106d239741b0838706063ec425188fd006a07bc10481dd04d219bc7138aa6806b00d465682291659048e2ef83251bb617243cc83030946493c295855707be048a23ec2ad16990c0e2ef85c50b02397418185c88737177c2e28593036e0b6a1b4cf4b20620da21b0c4b121aa0d821b8c5df0b8a041c782435983de060204dd08b1d4e026a174c2e105b5026e908866b074614f408d809a807b00f482342b383e223c2099c0c1090211f2052c305056500f601e8359093204cc1749233070e0dc42cc80a486e325a452642e982660ba401e84df17220232099c2e9007a04cc3188ea7018211fc53f830d172227bc47882af25d504ce01e82e9073648cc0e08f5d064629447be81190f561c9c0998e6d04020dc21cdc03d1b020d6424c927114c50d661ac803d0b2a48cc1c380a5a11a02921acc2e9007a0d6491981c11eba29447be846508ce0dbc7368d0106e10dbe2ca85b50dba17b487a8a9086b300f417486311d4e030423f8a6c807b0e6c37882e906b2166423f85b50daa374401e92831f0e1c64434921118621fa40fd82c9082d00f623f849b007a3e1c51792110fd2397c0fd82ff8b12105a01ec49b094216642da86d704161a8c23f8fe9204200f41b782330de216642da86d70d4640840f788731fd20e1c239847f098207ec17f893e898316647f483870b6a1b5c351902103de1b546e885411e6a30c4282908d23b2259a1acc39b06b21304250849b148a16549088fe9070e11ac239858912ae3fac20b88ec89830e6c8468834873749c41748f8706b211fc1cd849b0146225a1cdca2f15221fb41c5839a86b321fc24d8a7085d313041ac82e888fb4814060435986b24c0c6c09233182616541c38fe924250d6624e8497090211f4010930314890ba626083591efa046422f846508ce11cc262848105d113162ca83871fd2163426287bd099a39b468081b2899b2a246f68a5a898b0e8c34044c19b0e152491a44bb8e2a2b44116822b17a5120e15682b111a1115605892a688970ab497a42418586448c19690bf044e0902223d0631d82492a222c445138623d44de844b260620b4223444b888a270c47a89bd02ce))) (q (q (ReplayFast.packedGroup 6 0xa7c43582a3054f126c51842a38546237c4a48fa30c860a9c018899c854f0a8c46f886112910a8e14f886b064a0a8c51c85e1054e03046ed8a43143615242508fd3206d0a9e15183ed14710a8e521829f10d6127c4a485910cf61be49418020853f0c3415180c1148606cc090830d053e290a151ca43061a06cc916830d053f28e450d907514610496103812484230e6421141ff80ee14b20b9c211123102f60ff8a7d054602f407c809d03de25742c88a4b02e6480c53740bd857227c44ae81ff14fa02f415381ef04020ac42b486c30d96192433291b71d5226b4195829e854f02f40ff8a7d0a7e1f6415583a9054e0bac43e83450b7e37c21a2c53f029645d43b242eb8546292c25082b913e22574171c591222d0aae0ff8a7d057227c44ae85910546292c05e87d910e221f42509116854f0a8c52582b913e225742c882b11dde4b4c0d1833514ed0a8e0ff8a7d017a1f6484441ff854e07fc6e78a7712ba489c24b8a6e83ff26b405e82a314ee07fc525854116e203e42ee8f7883ff0ae44f8832d12ba163c15586f90df61c04324867b0caa19948db903b09420b8c1a181ff06890aae15c90fb13e10a8e15c89f1135a0a8c52586e305d50a8e15c89f112ba0a8c9718a8285470ae44f880bd0df21c0432486650f8247cc43e40bd92ba0a8c53e88f3057227c405e854915050a8e15c89f111e60aac1518dcf135a25740f884d885470a8c07c42ab94ee23cc15c89f1055625742c892d3058a3712189c48b0cc10ae601a80f91d5e1b742f690f515050a8e151895c854f03e44ae8eaf0dae1a8c0fc902115050186161859b233a07bc04e806124dd0a8e75786d70c921b642d8859103e20b5c0838f9514de480c525852d17fd0a7e19082c70b560c24728874e8523147c2d48e4284c742c448b414b872e052a126c465070901de03b8eaf0dba17b43ca407789aa16b4163858b00ee4a740d78e2080ef13542d68b0903de1cfc4368077049a094c2d882b884a7223c170424d80ee1cfc26a8b0903de0b8404bc1b310dd01de03b84d50b5a0b1c2c58b090a7a0e8c43685b1012d086e84e82b90bc5025e23285ad2302012410282190f5e025c0dcc2b9036506be1008b7c82571624160905d08e101de8bd85d109aa006c03b812b0a4216b416392e11f9e38e428a8d811d06372a0cec2011841066e0f782e1047e062e9408f8682fb14f489541739c921b6483f82d0800300048304009800200220b8c0010bcd02ae00080aa82d7000430141639ab213bc654412b8fde14840b58171025610dc26a816282571354290816b22fa04ac1cf83ea82d714840b5817122b20fec6b48d6f0a2214848ac84d507b60f4c70992c5166a35747448bb3080e33f43e38ed5031505c60b5852122b213542d685151ba60fec0b883d31c264b1459a8dcd1d122d0482c8d15122905c62908d6e82d7148401e8d7482d302b495341638b5a45f410d851282bb44bc10f407583f2133c91392ff1f6a058c03a414d9c423adc236410d8b2204320a3c1f108f904361568f9e81af0cdc3b64071835201c2067d19307f902fe1bd83830a39029e05380e51add029e9538c3300d902861b191ba80fb0a7c03e874519e9024653f8f65153901de7f9809c80eb3bb435440738a92227a038d22904a500ee4aa883f010622ca01bc0d7019e2e22000c001006e16d42ca8000806f00dc36b868f014100de000807700ea3dac75740039c423f3a000c091049a1d040008767006e1c9403886508003000c01d824d006e024403980711b9e1e3424f80a702d6041c0b481a3061200040a3814d094645547498b7e814f00ec12680910006373c3c6849f1f161d02048c03709261c7c01d8037092602443978f670c3e198c38d40918006177424980371b9e1c8c1588493006e000c89185a503f21f5c0c9873080df373c1484037806e01bc03987e100ee024488287ce812300dc037803b0fc2126c3e8816680df000c2ee803b00e601dc03a80910d761a54050806f014e126c2b740a780ee01d43f2910d09424c8c3db409180ee01d40488539014301cc03b87eb220a1f6a048c07700ea1a3403785390fd6201424d865a80df000c2ee805f8a7e3de201dc00100ee01d401d86930d6614e438b403b80021c3c0398077220a1c3201bc00100761c5c00080370e1d00ee24f807300ee00ec7b3861d0c421a34881875d0ea500ee12687890f2e00de03b907a80070a9c000c0010fe21314000807300ee44143ef4001849a00040d9803b0006017c01b8b6101620314201837524ce0dc202fc03b00060ca402f895302fa01cc038813f16f1017e001803b00be0c4483780a12121017e51b81550076000c01b922d16c2017c05984b7021a16dc104839d06e1017e0aa803b00060ca48718b6100de433c3b48091009e017a037c06f02aa233401b90e316c2105421884b50f1e2da431a83690e1641bc0268313220245748ca909b23d216ec89b403796c201bc03b807100ea10945cf819d0476054c42f8dff1775000e01d807700e200dc00183091759000e01b807700e200ec03a8b9f033a0c445da80030f1a0cb43ba40a180e201d41848b9c8077025400180730f761ff424887e0806f00dc001c00300ee01c420784470cf21a3439a403780ee01d43c687fd0a721acc37e92e30eea16ac1638e0c800701dc3e1907b0f6d) (ReplayFast.packedGroup 6 0x6f63cd84df1d5e1b742f689f705262a2c03b8a8880c3018401a81bd1b0e3abc36b827305b6152c54a807715220a460fc913e84e700d493881bc838b22ac5ab8964837b0714127806106662a641638629046625c42a4901b0a6215c454983ed0379093e8408f1111250716480896b049e09cc840817303e20a4407c852d1872152c54981c5020e2ffa148cc4300c109ce480897100c239a462180f8849f24044b88061112639a45d080f883f7420491341bd91263b82030c061006a06f454989bb12d640fc54c41bd806a01844b589bb111606f448086510102020c52c853d0746428c7389180837b00d403081bd210225c437685ed21ea2a620dec377006a01841f6889313764b244b54061837a07ec1278061106e059c1da8956849f165442388b11365080e030884683fb3e540b9810706b239b20fdc1bd006a25c40fe81fb108619ec36190f5137107f60de803512e201840fd88bd1da20b6a0fdc53d1ee906f63788965136a06f447d81f1233906f61928965110a46740f7887314da0ed45ad8a88831f444c416417383f61fa2096c2d903d503f6090808c8183068419e406f8a922a9a010c0fd006a008403780fd018204b415d8850825b04b40b980fd004217740c981fc818303040b9812d004203f40de818f236e373c4c0418f8182392453a81730b221b32060c0fd0042373c09680fd02e600842ee806f031e03047bc858702c222d20c7c021052203f2096c12d13b2008407e806f057604b4433818f093628b20c7c2e302e705cc48c80fd006a0d1c494417381fa373c010c173004203f410189290612128c1588d27226235b2010c12d031e03f4010803513b1063e1278021031e03040de913f0df236e2127c0fd1cba05ca0c7c0fd049e05ca010c18f018204b414a80210f7e481a010c6f9052a008470c90ee831f05cc14a82c701fa16ac0c7865d1d520cac18482730c7d063e096818f0b2248a433d8867142e48b40d9429582e603f40fe824f8a3e36120fec1bd018204d61588134837b01bc07e81ef053a093a0c7c0fd02e6059c3d2812d146a01bc0c780c11a1a0a7426a83a303de285451484991faa041c05b91e8831f059c0c789d503f244fc36188492051063e0b982d9037905ce07e803502e627540c781fd0182214424f858f13021684770854913b507f603780fd056a07f20c7c1730f0607f407e85a900de0a540608d0d0a3e13540c783970eca2dec733429582e6260449482c30b2216844ed84d100424a0c37c904b0d9d093e0fc80c082e70d1c4ca81731232489c24b899283fb03f401a812d128a04b44cc824113b106f607e8e5d132904b610184fd037a04b498f41bd825a06f416181fd0ca61ab420f930713b507f62c881fd0cf504b612784fd01fa04b44ed82c7159e0cac314900d0c7d04b6127812d0b2207f433d86f90dce1aac0ea41bd83fa266c0de8172849f093c14a82af067e07f427e85571c3249f415b8ab6852b093c07e854b067e13f41588acf056e0cb414a88b48527152c8a1424f840624a446281fd04371644734412d825a2294494854b05620c8416392e905b507f6096806f01fa496c0ce88c51ef217744ea849713a506762a582b125e504b62a59269249a1b02037c19d025a080c0fe89290b9a03f429e854105ee0a84452883100e201ba0cec1fd040624a415881fd033a14fc16d82a10a923a7c812419d825a0b1c0fe85d10b9a03f416d85430a924ba41278944825b07f416d81fd1232080c49485d10b9a06740609043025a22920fec1fd0182080c10d89db0ba2173482180fd0a920a4c0b9844b058e4ba412789d8852717440fe80c10406086c2e69043118a00c40fe80c10a7a080c10d89cf0932274a10dc5d103fa030429e85cd2086086c46a80fd03fa17340f884d9178e05ca10dc1fd018216442e582f10cca05cc754832b0435093e184824e843703f42d585d10b9a410c184901283fb07f43058203089604d20fec54104360c0c0fe421b89be1504913881f1011080e01a80fc83fb2bcc91341a3810619420cec19d060624620cec19d0a92150430590210d461b0c934903f1149067681f819d09a2297a0cec93b07ea24fa0bcd1a3055a41e207ec0fd0e7e03f40bc908d018105e607e873f09be49c48558a4100c201dc0b940fd9292164407e8a1b148628c477c802081fb0674435829f13ba16443d880fd0b96199432281fd245a237c1498fe51d860cac0d18179020e33da0bcc32302fe05e404081551ef6095411981ef1e820c1a0fec29f0b2227740ce886b01fa172c32286650646030410188df052607f47618fd504aa068c0838fec840703042c8819d10d60a7c4ee80fd0dda1acc2e5864f0cca1bac3e0832b133a0b1c52185b90c5103f607e8203033a21ac5188497172228e207ec203053e03f2101c29f033a21ac29e922d0435047e296811e833b379c0ce80c1054e237c19082b9133a0b1c0108a430b3e080c34f914884071adc37d91bf21b506760ce829f13ba0ac415388df06420ae44ce82c714861524974836b01f1067615388df0f62080c0ce42a7854e0a7c4ee85911bce4b9a15cc29f0b22277415c88df0526058406082eb03de428c50d84a123d50bae14f84d913b90ae614f89dd0572161c06042b9864205643d8853f21160534008823d04023c22155c59126110a8e32e871a853f)) (q (ReplayFast.packedGroup 6 0x11cc0838180838f02bc03a83a9009a11ca0dac86f208d04ce03a80af036a04cc0f583ed08a606fc08c92a1069213bc0e0c4a31b5906d603a87c5036504ce753807481e3125c01640af80ea02749958b2709f501d60f580f100ea2d8c01080af0bc2072c2658e5b1dbe066c08381330e0a11fc4d5419b8bc243cc239413396c642a47d592a881e30c34057cb63026616c40578075040e14bc01684a3177a240c66540af815e03c45b180210902066c89a88968337008424090ae815f02bc0788b630b1a223475786d70ea200b2078c0af24ca16c425184530a5e36b2057c0f11e22071c2f0832500ea3abc36b8649015e1bd40838b6303362712057cf11038e1784192817f04de02ba0d6cc411295066e0f6916a81e301d40788135805a126c82340f196c6212c7888b3a80eb2d8c010834b08fe256a016c1b501e201d409a878b035a066c010802d1efa48cc3e2811913d60e8c4fb80b7044a11ec229838f13f506d601a8074835b01d40168fc301e201d40d68dcf13ed06b60cd802100ea03c425789eb094611ec1848d72833701d447a813580ea00d40cd80f1125e03c44f5859f01e207e483989fc81e303c409a90290d8237448778956826b31f4078c10d005a046403a92331efa03c412089a7026a1dc447a83a30f8a02dc0108453136626dc739847b071d06467be85890bba0c8c0e09107030f15b4801413581e226d2086c1f9026903c6078810d0336061c016922d0322114c2518075061235b20c3c075030e01d418488f9094623b423d8d72833729b42158a90821b03c4086419191ea01d2086c243032103c66e7807581e201d475786dd0bda043499389fc825b378475740f1825a01d40788595005a07e44e0410da4e201d2078c0f1021a00b40cd81b300ea00b419381ac833703c403a8eaf0dae1924086802d064e06442f081c71cc21bd429e88ff013a498c0cd89b8832306cc016412d8e7e01d2086c53f005a398403a8eaf0dba17b4016922d021a43d452b410d80ea3abc36e85ed021a43d4546410d928201d2078c36f00eb2a6487a86c11ba24a0c5394071847e06ca030c323036a457a016c10d005a01c403089bb05861fcc44580f1153201d4549816109a2240453985a7025a42046188fa508da11cc22f83870bd504b69648527159501d6038802d021a01844dd80f1013642041784061805a01c454c802d00e201d4549888b021a164403090810b961b9c3558dd10c8a29643f9812d028e2402096c14d035e075407c4075805a01c408681fb00c301c401687f300c230c4164809b025a0012016c02d1b9e080c42385dd021a16440c88075133e489c33d89b50d86064c7dd89b680eb00b46e7820301e2211c2ee810d00ea26dc0c989b502c24c8c45c4075880a00b46e78203032203c4423810d0a9601d42b189b5058a422c45c42539426191a101c0f1065a064497c834283230ac4078410d81e20ac4016807112d6373c14c891e81e3018408680f113f10436030802d00e227fc6e78985125e17740c989fb0322017c46440f180c224bc016807113fe373c4c282c3188e27f2038c0711d5e1b5c078887303de44fc45e83d081e301c475786d7052201c43788755186204340f790ab12ce141411e80f0821b01c45758eae81e301841cd407180e2259404d859500e216d436b858d117a19ea038c59500e2221473681ef01e216d436b86dd0c9219cc16b81071f2a11cc43d807700420e1c23f83cf110d01c6038810d2116043443981ef0402080c25082e084071ee40a6410d80c2163404d887303de3abc36b86e10db2192433282d71d02094c1708f3113c101c603085b1000a01c43f3810d037b30c4164812d9862008c0089211082e08f41b092b7076504364398a53020707bc17040f1906e080c038c061025a1bc44da402d80e204340de80f102ce01844fb802d1512407c84b402d80c227dc0b38103236e498c0f788f906f22a340168a8a820701844fb86490cba407c75440f18206127c0de810d00e201841398591239a489c01889f911920a4c4fd868b01e10a4e030837903de27ac8db89fd0602191a139c061068e24ba0dec10300e2018448f8985105a09cc4d9410d80c225c4081807103d626ec4ff8a8f112606a48d5410380e2018442b82b1108e241c4444071837a01c4081888b0b560c24086418791ea0082086c2c72649040e038832b111201842a48857052a21ea038c061037a01c40868591030e27fc90788c902060cac4fe859100c21524737859f13d5040e16380610c52040c4fe823313f215248114187837a01c41638187151e23e42d5829d214a4554149429d830e0cac546854914d60a562cf82b12191000e0d78002830f0aac0864103858e18a411e90a522aa14fc94e83210b56061c17e82e7053a3f3c68681030f010a4e18482fc84e716440e2c67b05450436030892f02ce06a441c82db0a920b7403084a3155e2b043ee8d370ab501c6030807102ce24bc0d483131d8501c6030859100e20434907888310de127c0b08a890a7a0e8c6868a8b058a0a4a038c9ff00e22a3a0deceaf0db201842d8858d0bc606f41398295038a1b34907882502c2291a14ac0610b623abc36b85e30b1a19ec991886e84e720dc4428feb16724c8c41141bd80c216c42f1805f037a23e441183b511d906f675786dd0bda01840de8dc510ad) (ReplayFast.packedGroup 6 0x3fc453488e7113e01c44e682010061028600282db122a05e4099409d800a02349398132812f001418f8915095e06cc824809706660c1480985ad01f2086c16d409785b600144e68005095e06cc82480311229024e0028549122901be2a5806e8123078c11084b11e8101d684a8e09014100f615682b1119d001601e8097000900f600280a5012100160488075000a16c4057839f00c602740f7812501261cfc01e85af1d5e1b5c32481ed0256424c75881151c42162a049c0750366165405780630125049600280af00ea148401e84a31b61025e0488075000a06cc7e08333245a1e8412b809c812316c403a80050bc6017c03a9047012e07ac0c7800480ef0d5c01040758b2a01d403b80910127024c75c4091800a02440c781ea8123072c04840938316223a048c07700ea00142f0881103fa02ba03bc00507da01dc0024075800a01d41868077a4e200f40f58eaf0dba17b497b92790006282a03aceaf0dba17b43ca800500ea01dc04882a9035902467ce8eae80ef07ac241817700ee244203ac0051d5e1b546e8859507624bac855880f05520cac4a581eb00ee233a002c1f5000a01d409a88972502209a03ad27103ea00140488eaf00ea163444b86d91d02298c40381bc812307d444b806310e6298c0f784a105d100160028eaf0dba17b4049830d236a053c01690f503ea0242049c005061a07d403a8eaf0dbe1a749388a9d00c60d92002c5b1000a024c0fa82db076224ca049c20303d63abc36b8649024a024c85b81552186254a092c5b10406150404a83292231024e2a08329020e024c16b81ef024a1c2c11e82850ed1080e75786d903ea1634101802d0762480c53142039d5e1b742f681f521ea281a0c7c0630b62063a100c499005907fe24d802c83f7109c8c98428825b0e4c09641f5a11a1cfa0c3c541070e10648d284e482e7407486b413da1f22a1a099c173027a28240998899061a06ca099ce7b150200b42308aab0b3e126c09982c11bd63b7477041339cf604f45048133063e17840e581871cb505ce5558e7b150200b42308133027a282478881f4827b25e40b98899027a00b20b9c173067e00120b9c15902e600b20facded14c905ce1908899101a07d40b98541012a36647de8363047a3cec7a041f5823222620b9ca6521c212643e8413d89361644555867b0df24a0c540412d874a1d92092c32123fe1eca08fc53f06420b1c100823d252e3f0410a4003a53a0b1c00141038042177434c84cb032a04f40fa40f18dfe0fa401040ed81da27b4078811e81db03b44f7812d125a04944ef81f9052218cc0818fa9040e0adc11880650042327c1e6876f193a0eec64b410382061774991412d825a0496496810302e627b407681fb0fea04920fdc0ed13de00841c48f8d13e505ce24e811f925a03b491389ee81db026c4ef892d0b2227cc081928513da17740c980bd01da00b2081c9f5125a047c42a817313be21cc250810282e705cc4f789f51d5e07ec36b417393ea05cc057818f83fe352a08fc17313ea063c101811f13dd080e4fa818f125a3fac46383290a82025408c9118823f02bc03b811e831f063c4ef41fb852224b20c7c173031e1b5c351802103f627bc6f189f283f727d40b980af031e1b742f6807724f202f20c7ceaf13e905ce4fa8f97031e48cc1c3817313de1a8c84289f2831f018c4fa817313de3abc36b86490d4624b443981ef1de105ce49689f500c636047368853020504b603189de824b27bc0fc80bd024a04b44fa41258bba02f44f78125020e11b422f8381178e260a092c9ef03f227bc8e380bc80c704940318e5f0b021fa42ee92dd0ae504961cc923300c6397c23285890fd20e6408d81250e8e4c8420b926716ba11740fd412580c61fa472f84650b1216142c08399028204942e082770b9e402420b8b410ac9049603187e9028204fc01a8e5f08ca041c47a81250732148c2df844d02e6063c7bc87e92482499a0c7c4a30a82081c0c0816705b6063c97d883b18d1063e80a88a1239a15620c0cfd5259222820b9c02d092e483c0c783f680c74c0c1cc81810fd205cc23592c11f4a119c0314181824a060429e820316e200f452392a88407224c09287f7030214f42e8802d07321fa408d846b242239ec22f86ef0dce1a546e8848f029e459c3ab4181805a0e6479a81811126028c3f4811b109a11ac7d2845f16ba0fcc24686951cf61bba0c0c1250b2a2dc42c6803d0b661b640518a470d9904961cc846b0b021fa408d923301460604092919316be2f1c002830516b104961cc92330146060423585890b0a16043f4811b024a080c10c8e3704222d7c3048f191b9646d40024203a422044c3d3806313c904960c083992466028c0fd85cd178e00142948305024a00f417d41fba4220e649198421230106d61158d2683030e6490887e905fe11aa099caab150248946a640af826602bc0c08e09008601d40f58205064a41040a6413383f602bc0c08043026601d4013806d016a03942018e45036907ee0578181008601b40728ebb03d506060c08133014601d20eac97708664a320e3c3a30042391470f86fe830307540998075015e06042778da303d6114c27881c706b6350c0fd8b490456341a0fdcb7b03c6087410280b3064a354a0f6d1970ccd075603a80af030213bc6d184531add060609980af03de)))) (q (q (q (ReplayFast.packedGroup 6 0x15242cf82852191022e001800500c20cac01681ad01fa06f2030c025005a054c0a7801b061a005403084610012023416386290466022c09a81bc811b006c186802d00c21184004854901da30fc0fa406180360c34012802d029e005400180050646023418a8f410b120b0416387f7014200242c784d10d5e1a4437d8dd900c10286096846a811b006c1868025005a054c0a7801500060014119800909a2022c98986bb0d661a5437e8dd9250606f2045c23d0476150404a8251025a10a2030c549034e458c0e840259efa162400d830d002a0c8c719823d023a023c393401b805a009419180610a82025487185e306ba312400d4061804a000c0028257001215240308707034901860048003000a13442c79075037a11842cf80a10df2082c3678dbb262500960018005004a04840044025829e00940d28491001100960018005004a125c2c78de8804b009424b814f00c20022012c497029e00940de80a11d5a3b1a030c3f5220636fc0f64025a1c649942f1401b812a018487185410646254c05481c306ba0d5425c83630ebe04b470e40038036216c016801b001248b419180250a92056c29f800309320fd42c892030dde1b9c72486950d5614d46f285770af208cc6ec82d1029e07bc18c8ec50f65000e0d38285120e000c0e84025804a00b400d801502b6002491680f90422155c046808b0a7e0e2c2968e64811b0a3c24c8f7681170e2c0de82011b39009600d922d25e20094063843f0116023400a853f06461ecc0bc8d0081170094221843f018a02d406381d9097e00b400d8009245a08cc045814f02aa02fc15e854905aa06f41428b07000604c205fc00901f2084426982d50a6e39f4112408b80360054191817b04be096c13a402583b212fc00d8015064604f405f8023004a0554046876d02f6022c27940bf817e006c0a5821d06460c6c18c81a1061d052e00d8015027a076425f853f064608f4014821d02f6097c0a5421d82a612b209ec1d9097e023c08b90b4817f030c256401b805a0c34251830d001248b409e82950532006c229829107ea36841ff84010536031c013821d017d0a6e21e83fe85330c3491680f90422155c6c08292852b3f0400186c6827b0c8c2c085830afe432c14a85af023e04f214ac3230b06432c2bf8581069e04f2149c45309fa14b46d7429190c60742142c2b1034d09d629f832304fa023c13a823d02961d9213bc54b113500ee039803a815f0fb4002830d00e6163c92580f881074b24057808303a103460688be08337396c0838ebb03363b7a01dcfd5007506ee23681bb2566303c0a24273800a07e40ad823084af125c24c81a4849f01cc0ad80a51eea14f400282db18fa3dca033c3c500cd080e1e2820283fb0f140fe4021875a0082126c3c9004108fe1e58020842b0f340104205878e0082100c3af004106be23d80208173030c05c41ad893215aa08fc1af023d033e21880ce82f30e5c12640c986e60aca046c323011902e605c80c882b700b40ad81790011056e004815b1cf619ec37c928303d505e60ad800500e6126409081be82b7056c00481bf03d60596016816187ea0a6a0adc205211104f6472846a826b12647eb4133a6263f1c40740a1a5060022039c21503fe0284051800500121344038807302661a843a541338b3e3ee2097cb77202a2f342ac412b9096083c44a412587ce3d24010405380a60082084c27700ed02361678b80801304942cf925701f20024046810902b60d1c001813c821302340028109035a04ac04a802d1eba0b6c09a8497244d04ae01682db02f2001424d92268213001416d8201244d02360958179011a06b4084800902b60abc16d859103e23772095c161011a06b4004815b065a04f4163832b005a12641918317029e0b6c0b281250d2a3b1a046c00902b604ac09981791b320584195832d027a0c8c046809d1e8204bc00285cd074644ca0b0c10900124c3c0ad4133821200240ad82db02c2026c002c005026500ee002803a80e7001403940f5800a03d207cc00501f108c60028566844b00141d3421b800a1a5a10ac00521010846002931a840b00143b14203800a12120fec005090d07d600289b083db001453d41eb800a25820e8c0051349072e00288ea837f00144aa41bd800a293a0d6c00514d1069e00289e8834b0014530418f800a21e20c5c005105505e6002889e82ef001449c415b800a283a09ec005139904d60028aa48257001440d4125800a2a1a085c005121104260028914815f001446140ab800a23da052c00511650286002883e80e30014440405d800a213a004c071001206fc74c800902aa001403880091036346c0478f81000a00b40388009061a2a9424b881b0022009c19b83610656053c09e4009800a01c4192881b00122a942f087110141002600282db113e1644038824f001202840ad8e568013001416d8071049e017416180091c9d0286002807105b6093c964805c8013001403883251036041c00485e10de5002600282db113e1644038824f0212042c02e8aa51cae001416185a10b2200b440a8aa5034a069c91485cb218e1b9c77086530c9e0cbc34691b71d92375c8818463085a002405581d105c9017600289cd000a0ccc7e08071064a0c1402e8d510b5a170a04bc68d1ba21dcc72c4071800a025c552831f122a0b6c2c881f10142) (ReplayFast.packedGroup 6 0x89c019900d06a615242414091842a39cc6ac4015806a000c295801501223df491983a925b613bc83e81f281e7000c23c8e351a9603ca08ec03500060c846ed846d08e6162423284671e360eac022804b001a05fc0a2800f1f964c5c11d8476822b009c085c75b047a18a207cccc915fa08fc65d40af9ce641c2052c0af1dc5025e05280350006025c2ee80ed056203e40c9895b0b1e07fc7cf40f9806a000c07682b1017a16946e7891c814b31f421c409782ce029404b8167035e127c07c40fd9b3e03f46d94103800614ac15284791b3e36cc0a080fd847e2d4207ac16723e203d40d780f998fa181a07ac03501da247488980bc81e704fc00240ab806a000c2d48f0115ce040c06d813f001a11b2052c035209a03b204bc003006a025c47a802d014a02ac4998395126902ae04e80ab0b1e06744ba40ab893631f477040a5a66e000a04bc003006a23d403180a50e8624ac49989170942496449a8f190b9e02ac22f8589005a025c32d40ab800616a4236846b17060e44089874c814b0d1c00188f500c6248c48d858f094202940e28166814b000c47a80030fea2494491858f249502762ce859f017900d601a8002803302f400c89a881372b8c592803908ea02f204acd371c2d001e0018207006a0adc1a687870aa63ea40038c9b1716075c5784073840e026c03980948137000c1038035056e0fec0788df91942000c1038035056e154c7d44093827e11bc049409598d237e4633407380e6000c1038035056e0f646fc80951f5212ec09b8552812b326c5ea8c9f1716326457881d7026e06c2039c003006a081c15b8073193a000c10380350cae02549068166812b000c01a81a9241a098c6444073840e0adc07e8c9d056201ca049c003006a34dc4d792fd01e1023612089be811706bc7d4408385e222ea040c8cb02ce21644f181a3130d01ce913882e80e315fc2c18e0a80bb000c47a84528063050402940259b2a36a411f8b468013000c2e085a900a5001600185dd15ce317c03040038006001400481770b2203b40128005037100260168031012a00c402e82af001201c40398499064606f490490ef03a21c04163821b011501c600492e680bb02ac05281cb08c216440404031813603ca004c5490011006e1b18044801f16240cc8dcb0635001601680050036003c0ad830d0b22009600480731a99003e00d800f014a16442cf802500e6024c770400f804a003c448803100ba093c002405d80e600140cd8cf6806301cc0188005033606fc0c781d101061942018c08d0037006c002800f112207ac0fa82c303d617840cd8e4f00e6126404e81bc803707ac2c8800503360c94186800900e601c43a88fa31c9e1be43598126800b000c00d80730062001411892fb001100c6018801b063e003c995811d0d7219aa018c01b00e603d4018805d0b2207ac0b2800880bb01cc01880f900ba07ac0b38c7d0eb1017603985cb0c8a051c02e40f98156042c049875881eb003c2d6812d10d903ce00282730f920022057c4650e4e1e9c56640819bda0022023c4a31ad900ee5958d5b049a3582007c557026a003c057803b00c603e41088114807703e42968d4b0a96155c1494031806206fa007c2110aae00ec07c859d026a020407980630bc23e54023800e81e7018c07a408181020494079412b88ca11aa092c13509da3dd407c803b00c604562ce80f5805a128c12b8ac11dc103ce01d806301f2002426980f30156072c3fd802c81e703e400484d30b3a03cc29b86b704161a94361850301ea158c09a800901f200ec1cf824b027a2acc659840b1d1903d600485370d7a19145cb8bcf044e2eaa079c0f3172e09145d58ed51dca12b45df40f38492091c6528ed51dca12b46664081807604d41cf80f90aae0844561808101e603d427b8115025503ce00484d300c639c40928d4f1dca0afc74b83fd01e606fc0e5914d1f820742092c063024a0ff409e80f31d1236ba09ec063055a072a092c063018e02d40628f711a320494744878f01e62f0412381ca810308442ab8e111ce20f0c2198dae807704d4296803b0aae084466780810bde39cc27b408181f214b46cf820103d607c4055403b81f214b409a8e71077e352c09e8081040200ec0f5408183362fb46b2862f02822d0c52e8eba807739c41df81350a5a352c09e819b03de00ec07c80ab0a9608046cf82691b2d00ee15682d70c9a190c12a80811a3600ea09ec0f90a5a114c55e8d97040202ac0de81ed093a39a209ac0f9072a001202ec05d031500c60e5803103a10176039803100b904ce60881db1ea104c60ea8452825b3974001c15b0012000c2a48591025701cc81241278af20b042ba813282432ebc62d815f17c9047601182cd03be07740cc815681fb0adc32b812b190502fe80a88a1024e3a72054cf9903d200a2050cfd518a6122464d40958b2206fc0f5808d82c20022045c2af0cca1914045406180c2131a045cfd11b6d01862b684ac804b0c3400dc1b300070024012801b061a0184188832b005a054c00180050116424483787f7011a0fd42a4880f1cfa442a046c1d1034e152461f408b811600b400d830d00060014046816101fa069a046c025005a022c23080610672000c00284d100360c34188832b02a6053c00a858f06463c0c0468541012a41bc81e82a903f639d40c3408d861a)) (q (ReplayFast.packedGroup 6 0x8fc1148cfb01923412089c0470016004c0a0802f001204ec0448b4502263624234811b197e08b41148d3f1a1e340a08dc4ef1b1d044e0058047002605040178009070e01d2078c00b008e004c0a085cd001202bc96d80f0819b002c0238013028200bc0048075808e04ec0a080f108d602bc2c4850f06fe128c0ea86b51b1608545a3402f8016004c0238147026a011c04481410236044c0188b491b5608fc10a8d971b1a0dcc78e927508d202ec0638ef70e91002e017801300ea0334005404d887e04aa005c04d15ca07fc0058aec809b04dc023400b960a07dc005812b087e2d1a005cb0500d2011c069815b009a17342e7800b15ed04ae1e18edb025507de5a28b3f07de11d40698203017a1a1410781f7257507fe09f8046819b004c060c141008d01d602380130282004c0178047169204ec0698075019900d601a80c0812b00d404a41fb806a4b52040c035010102fe01a80be832300d43d9412f806a04ba0b9c03502e500f601a803c8007064400141f383e6000a0fcc83d000507d66c2800283e300d47d441ef806a120a0f6c33500050106020800283d700d411c41e5806a424205bc0b70005078601a900a801b000c01a800c83bf18fc00141db806a195a0ecc2170005075e01a8f8283ab00d476c41d3806a3afa0e8c4490005073601a913083972b7c00141c59e6e000a0e1c5e5000506fe01a89e6837b00d486841b9806a3d3a0d8c0351edd06b623c8002834f419c00141a58d32000a0d1cfb7000506869948002833b00d4643419b806a40520ccce430005065e5738002832700d48c1418f8fea000a0c6d0eb0005062e01a8fac831300d48fc418792f6000a0bdd18d000505e601a911082ef459400141659792000a0b1c0351d790586843800282bf441c001415d806a3ce20adcf190005055671a800282a7384c00141518b92000a0a5c5c10005051e2df8002827b1774001413b8b7a000a09ac5bb000504b62d58002824f16a40014125806a262a090c0350399040601a8a0081db00d419e40d58a3e000a069c5230005034601a82b68153149400140658b8e000a02cc5c50005002e0018f5b118240740f083f10ba616ec005402f806a000c02c802f00ca004c02383f107de013c1b980d10b9a173c2dd82b700c623d408c811308d2363c05440d1800600d476c8e1a812300d40804059805e01646a140898612000a017c00300b2004c02380890612000c29180470b7e04dc09f80d118da00d466d82b7005e3f7c13285d2805f00d466d82b70486034c76c8091005e019c2f8863701aa334c0e982351c060a3468440d584ba09642e940d18006148c29280470b7a015486a8f1f102e12cc2588223193a307c6398d4504fe00bc0c680670be23d7c69e91911a8103361458ecf0965024664490d51939022602c8089000608a4291852500ea02442b489a10d85024650c8922811700d415b820719390226114821300b308ac0098059000623d40238f1f11820aa40328d070b7a16fc6c78ecf04e20bba02cc00301aa004c1168cc31912148c8068c8f05020224013839100b102260018523008e16f40458b8308d612cc0f3808907aa0b64176844501ee301c662818918a9022e001804700ca3b3c184828a8113079c0ae407580060c24023405980060194023822d198632242de8523043e079407880c725f9004e5fa8003002611cc2368bf1008e0f545f4830900b211d45e18c0f17e5016600180350026018c23685810b0a162423983a10a46016402b8047061201d45f083e315ae16fc7d4822d04de2f5a03ac0791ff2435415f90d280b3000c009847307c62b5c066802b07aa2fa42368bf1008e019c2fb8687040611d45f98bc30612303a009c003008e2fd42df8bf1002601645f4823f15ae40c470380b1016a132c2528bf280b3004c7948bf28027000c0238bf517e22f9c1028be9042a2b5c1ee8bdd00262f84141909500ae034402c85bd00ea050c036813b17a202cc5e1818501160df41bd8bef15a602245fb8509024d02267af842d0bf63d5404482431caa2f5a045cbf117ce085456b806d016a08147168be880eb004c5f08bf517e22f9c10a8ad7040a2fa41ee8bdd0086089c5eb4013806a2f9c5fa8bf1042a2b5c1028be90d92004c76c8e2c80d323d40014051806a03b2026c047045205045a44047800601d46b7852300a2011c654804d000601d46b785250a4601a40378d7080d3000c03a8d6f0a46155a023c00300ea4c84023404980ce17e41014047800601d46b78525216e012403481972652011a034c00300ea35bc2928c2d118235ac6b68f2b1abe11d42ab80bd0a9635c2024c0491add01462ab8d708093000c0248ca900ea149499085571ae201bc026c1f918f9012600180750a4a407446090b7040e0d8403a8d6b18b601a40288049009a2ca46ac8baf02422f94066815080eb000c01a80910b5211242e285cd0b9e049484a807504f6000c01a8091089204942d485c50b9a173c03a8ca91e0235ac15b8b770116348a03ac075040d049600180911c2635ac5948215047e35646af80c91ad902466b58125025a0244594412d824a157c0198135025a32a209ac125078202d477f412d825a038c1138d22825b0494645806c824f11042ae41259abe35ac11f8b29040a356495380351ade35647a58d231d9614ac6b8816309de) (ReplayFast.packedGroup 6 0x6e40c980ff00fa38ca01cc03b006a029c00b803f03723c2c04880331f92010c1e18039013602f4115923a807f00fc0538556807f029c01f80410255010e67e898d01522302020c03f007600d405d80b5018a0edc0208043226e05240b68111022e0d82020c43f0866069201fc03b002e00cc053803f008235cc0da809a808300fc01d80410945010e090913680830c8409e80590b0618a40bb801704c2263201fc017014e00d4019803b03a60754020860f0c52160c02c813d041a12ac04d8065045202a46568267007d01060e980e7226d00fe0ea81d30c1e18a42c48583059a01641af81e0807700d401d81d303aa038c0f2860f007e18a42c182cd00b201940f080a9237500fe01a8063006a00ec071803f03aa0674135826d0082010c7fe80468087057c0b28098808305dc198403b806a00ec1f28046807700ec01a81510b9a173c13e80d9007e018c0e58098807700d4031803b02a2173c820803500d601040ee80a4808305442e785cd0396354a01dc043006a02a41f18209007617342e7836301b2018c9198098807700d41f1840d00b100d6053803b013e04f40aa852b0a7e00d4020403b814e01d402380b70a5604f402c85810076418c0f5403b814e011c755803b00ea14ac2778017131901d60aa80b6802f005c03a81e300fe01e409381d100b20c2c7a84079802e01d403c82210962004408a4075802e01d403fc1d303aa31fa03ac075025a01642e785cd00ca071403f813280eb04b403281c50191005e03a812d038a016403285cd0b9e005c064d00d01a6027a00bc1bf04f2074c0ea8017008d01d60f1838d024e074402c85cd0b9e17d4099403b80ea00ea043c1d5010d029e093815301a6016409e809e8147081411f80471a3a37f4588407f8152027a01cc03300fe00e427f90ac800306f400083f3013e028c61a8dc71a4e3bf4053805b0065029e693900d0192403c0f7405b9aee0f941158b2c8003029c02d809f014603340238c351b8e3ffc6b380e10f1e11747918287019603940748bb1165a037c01580670be218dc0b58001030a060c6aa8c2f062203b417a8d131e0e00ca070c5571af1037e1068c7b18f20cc421d84a91df612ac6278c77033e070c5fd822308ea04a401940cd9a4e30d402340c9a01a088c802812d1ea20162053c047186a358a051c0d302a5027e04f80a30192351c02380a71c1e004461840c9a54e0306056801f1861028e05180b7808e0834755845300ea0e8c2958d65047e2cba051c12700b217340518131008d028e1068047227637e46b1823f1659027e2298046810f038c704909503c1020e1108223004e37da03bc19f034101d603a8b25042a355a03ac205047e2c8a038c67b19fe020a01ac0e1027a055402c90311dfe3dfa017c4b105e5007e016801f020e00d4072800a803f00d40728047006a01c401780e501b211b4058910f1b962d2c0be81970bb6007c05b8089013a03d42c8867b0df217542a4827680e302d401a80e5005e065c05884a5004e036400880751e3601dc2e8854100e211b40bf8dcb040e1d5c1958087012e141c2c8812e810f081c2ac8cc080e301d403b85cd006a11a4043814100e20162043c0770b9a00d40a0815080ef02d4013803501ca01d478d80d90806109203ac03501ca0304239404f80ea03240808b1a806b009c00f8011013e042c01780b1006a07cc19b85cd00c100d6008801f006a027c013810b00ee00bc05880cd0146021a01ac04f0a5600d2067c027003e004408581f3066e03c42a1409f806a013c2958193023e02d405884ad013e06cc051808905f1027e09e8e8a810f114c04f4077809e00d400f80110a56034408f8193022900d603b917501a2013c05a80b30aba009c1de802f019602c4043805301be114c09e8e8b00a6114c0cc812d006a068c07e8223019e30f45a181ab047e10bc5778ae9161611d40b840879a9601de027802700ee00bc78d805301e203ac06f841b010e173c1b181f5004e004400f875b0162008c0c581b302ad021e027802700ee3c6c02980b1016a00bc07884ab003e03ac008875b077a008c0b080870326055c1798b4f1b6208fc5a14101849a34d2078c44f032d033609e8060809f013c10c8011004e007c16581df009e086401380b5003e008c0088793030e02d473c404f816a009c716804f0326007c01180110f2602c40138f4d02f6078c18e8f411b9503261028215162d01d658a8d2f047e34c2027c01f004600443c98127016a02cc01381e70ab6061a017c027016a38b40e480e901c202d470b8024802711a4006400b808e004c09f81970026011c0058141005e002409d807502ce16440668387009e032407884eb08d2007408981730a821d24160811905a619343538f6d23ee445c08040c9802601d4023800b028200bc00480c901aa3de4089cb7703f6022a064c00b008e004c0a080cd00ea059c0178009027614ac08c81c709d23f8c160802d0bb6393a03ac1130016011c0098141005e002403a80470276004c005814108d2046c0648af7198208fc7948cb48193004c234800b035e0144023813b027e02240a0815b035208fc11680c91a66143c09141a995da2c641138341160a4314599415b802611a400581af00a20464023813b027e04dc04481410552343c0648ae515da2c140d48845106a40ec16f8f208193))) (q (q (ReplayFast.packedGroup 6 0x48cc23983f1037a3fbc1b140018026173c010801d0b9a000c0df80010032136c0168017182a49da000c0250b9a173c00181bf0042014c0008087212a006a016c5cd0b9e004c00181bf0042007400c84db002e1462012c5cd0b9e004c00181bf004204f402181cd08a604c46a58c31242200ec00b836308b6107421b85170211006601085cd00d2437c8e281d8801f15244e28549024a043416d400d873e0e441d0801508da119c0018173005208f41c8801508da16041d0839f009a012c2e6814b07aa11b42e685d1005a000c23381730052073c121803d004a004c22f8007008e466c3bb907d06c2003c19581e502ea053c0ac911d006202740068019246e375a026c01508da004c2c4806307be06340d685cf1b8e06c2025c003064205dc2e984a3004236b2018cba5167a019c2f885f30c6e17f473f808500ae043c0778b7316ea0a2411a400180620002023c2370001010e22b8000807f04dc000403d82720002017c141000100960a180008043051c000401d826a000200ac13f000100365a28faf167d001e000813f001a034c06a8015003a3c6c6e0846d000e217200ec001027e11ca00ac001001a051c9918002801b049c0a580030b9e17340df800d22ea0532006c013024e052c00180170002005409f847308da2814006806301b5005600181270296173c2e681bf002a07540b184db01710056093814b0b9e000c2e681bf0026005400b8b7b02990056000813f0006049c0a585cf0b9a06fc09c801502de023c08292990a2a14642b284410efa0c6200ac1270296173c00185cd037e004c13c81e309b61592009c0890001001e025800c800700040688007007a000c2398141009e07c42cf81b703dd000e001802d0002004c01a84eb011200f40d38007002a000401281670b2200d474a8013214613ac044803d034e02042ed80710119000e01a80131d2a428c00380050002000c01a801309d6051c044803d034e001c5e28e9501a204e409f846d007e16247298051005e154a009c001000e00d40a38025011214ac00e88a103362ddc0018bc50ab2094c04b903b020e11b40dd806103922b64009401d8002001c00e80350a563a541c3803d028e009402181f103f6076c0018bc50b1e139c35386ed004202ac0cb83a5027e4744009846c80430e1c27386a30d861a846e886f7094e3e342b085510a9e011c5c98af9196e32f4204802107f219dc30082ad0d7d011e2cf804700aa08fc5c68cb902ba01dc2ec8c65180a0d040c2836c808f2bd423a8afb00ee2b72021c001007a001c0688c9f193208fc045845715e100f60038035004a034405780d5040e00f47948c81034a07ec5bb8ca0807b000401a8007015e03541038e1f0a12143c0a3813b004a0344235923308e61624016902f020e04fc26480c503f6059c5bb8dcb0141001e0008035004a0224034806301a600e400383d907aa00b40958083009a48cc23980c5034a041c09f813721722ddc2ed8072807303740004007800201a4103803501a6018c09d802501a2001c0fd8b77193e2bc40fe86870bee00e41ef92330126325c07d8c628073009400381fb00d22ddc04540078002018c034803501a6051c04480031c8e00e40ca81970986068c09f846d095a0d9c06380068073000401a814700d2081c069808901a20f7c239813f026e018406192590446154c05e40358002034401c8035027a06b40c7813f026e131c0269259017a00f469c8d4908ea3092020c00107ae104a01cc001011200d40d6819901e605042c08127040e11ac05783870aae040c07c806f11423a6c7124035804a03440fd80351a9601746a140358946081c5bb8cca804b00d40688039004a01a41038041020e011c04b881d055a010c2ac8ab125a5011e00084af011206040c4810d23ed010e04b88328083000401c84af006a009402080431ffe01a41038089094602fc6604043800211b423385890b0211cc0448f2f02ae04840a283e30296173c0c54041800211b40128473006a00e48358069011202cc05880b500d63cbc8508145001a3b6c003c223000d009601c84af08a6002c083846d08ca010405680b1016a007c2528e2d008a0092020c001095e114c005810708e600d404492a700823cbc0908144808300d425784530016041c2368465018a38b40208145012a0092020c4530016041c2368465018a38b40cf8024807f0004236846708e602247e58fcd1b9611540a24039800200d4257808900c600ec01c817900f63f2c6188011004601b40a28107001644ec0ab4039800200ec0318035095e022401c846b08e616240839241001644ec70e85d1031500ee03180c08073000401684970746081c1c38035095e022406884a3017e389c0ed8ca0806b12bc0d940338642062a00bc5cf0b9a078c09982971cee0642000c047002e000409e815500b20f7c2064001802e00cc02383d900c60002019c04702a201942e785831aee10d44534017813e00cc00b80d1014e00d401c803b040200f201dc01703e100e60518d24806b011c0538eab1ac500ce02384bd03d9005e00b80330866011a019c0350072018c01a81c50002011a00bc03500720714023801700c63ff200bc035002e00cc01c80470076016c693403b806a071400b83508073071404f4035807600e47e5803506424a8c18b82cd014900ee01c8fcb0076) (ReplayFast.packedGroup 4 0x75c7bc80028013001c004802f08d900260068005000200d4004932308a5003600380050002052c2358b8308da04b41c8800d00224cea006c00708d60e440008005029604b42368b83001a004605d80c50372035c68580050002052c09680c50b060042006c00d000200140a58583025a018c7ff80118066000a006c00708d60e440008005029604b42368b8300c601a4005807b01ee00a47ff845902ae064c067400b800e00542364007800a00040c64005800a00e4017801702d211ca002c019002600140018173014a00440118027059a045411e8361256e4c5c0ab8119246600340a2400580320004001852b2646001c0028019002614ac001817300020474083932308a6002a00cc00100be000a00bc02f008a11cc00f92a68003000c00085cd0b9e06fc05280270022004c00b80910215005e00c80010b9a173c0df80a5002e018c010813d06c6461422c81c0803300042e685cf037e02940138011002606e408540178002004c0108017025602ec0dc8433076e30ec001810b0149005e2e785cd002e06fc0014017800600041dc800700c601a40098021003a029402084db002e004428a80190ab602cc06180991e5e0cea00cc0190022000403180130b9e00742e6836303a63cbc46e814508d207a200cc00100c6173c010813d0b9a)) (q (ReplayFast.packedGroup 2 0x3a1c0018391006a05cc77385570216024401b800d18fa01bc117800e801b00140d6803f0016065c003846b1902367c5a88c4b178236cc23a802b0091000e0048019000a06b4003846b0002000c1038f5b26463c6a001c00900060024003800b032e001400081f91d0e06b40178fa70069000e00581970002) (ReplayFast.packedGroup 1 0x1000a000c093814a8007001400481ad020e002c0cb800708d60e1c0cc812d170600040fc802f0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28185 : (runProg 6 (evenMask 217) (s28185,get4 s28185 0) p28185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h47 h52 h54 h56 h63 h64 h76 h84 h90 h93 h106 h107 h108 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28185 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4667,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z5632,Z897,Z897⟩,⟨(R (R Z1922 u109 109) u117 117),Z7202,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3380⟩,⟨⟨Z247,(R Z5027 u107 107),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5805 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2259,(R (R Z7483 u47 47) u108 108),Z2259,Z2259⟩,Z3716⟩,⟨⟨(R u65 Z428 65),(R Z5290 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z6808 u28 28),Z1392,Z1392⟩,⟨(R Z2634 u52 52),(R Z7616 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3886⟩,⟨⟨Z705,Z5431,Z705,Z705⟩,⟨(R u65 Z1703 65),Z6932,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),(R (R Z7788 u40 40) u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4926,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z5674 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1971 u110 110),(R Z7244 u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3458⟩,⟨⟨(R u7 Z302 7),(R Z5193 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z5843 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2368 62),(R Z7519 u47 47),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3775⟩,⟨⟨(R Z514 u12 12),(R Z5320 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6838,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2695,(R Z7691 u28 28),Z2695,Z2695⟩,Z4194⟩,⟨⟨(R u71 Z751 71),Z5457,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1753 106),(R Z6980 u52 52),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7834 u40 40) u47 47),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4954,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R Z5698 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z7284 u40 40) u47 47),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3530⟩,⟨⟨(R u71 Z329 71),(R Z5218 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R Z6705 u47 47),Z1235,Z1235⟩,⟨Z2500,(R (R Z7558 u40 40) u47 47),Z2500,Z2500⟩,Z3826⟩,⟨⟨(R u76 Z586 76),(R Z5356 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1614,(R Z6866 u47 47),Z1614,Z1614⟩,⟨(R u126 Z2818 126),(R (R Z7724 u40 40) u47 47),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u76 Z797 76),(R Z5490 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1816 u107 107),(R Z7036 u52 52),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z3118 u108 108) u122 122),Z4534⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4994 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,Z5736,Z1109,Z1109⟩,⟨(R u57 Z2095 57),(R Z7396 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3617⟩,⟨⟨(R u71 Z365 71),(R Z5259 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),Z6753,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7587,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3864⟩,⟨⟨Z663,(R (R Z5388 u90 90) u107 107),Z663,Z663⟩,⟨Z1654,(R Z6891 u28 28),Z1654,Z1654⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R Z7750 u28 28) u108 108),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5600 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,(R Z7123 u40 40),Z1857,Z1857⟩,(R u126 Z3306 126),(R Z4623 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5641,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1933,(R Z7212 u47 47),Z1933,Z1933⟩,Z3386⟩,⟨⟨Z270,(R (R Z5032 u109 109) u117 117),Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5817 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2304,(R Z7496 u40 40),Z2304,Z2304⟩,Z3730⟩,⟨⟨Z446,Z5296,Z446,Z446⟩,⟨(R u76 Z1430 76),(R Z6815 u47 47),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2645,(R Z7626 u40 40),Z2645,Z2645⟩,Z4074⟩,⟨⟨(R u7 Z716 7),Z5437,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z6944 u52 52),Z1724,Z1724⟩,⟨(R u121 Z2963 121),(R (R Z7808 u40 40) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4933 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),(R Z5680 u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1976 u110 110),(R Z7248 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3473⟩,⟨⟨(R u7 Z316 7),(R (R Z5199 u90 90) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5855,Z1182,Z1182⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z7526 u28 28) u40 40),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3783⟩,⟨⟨Z519,(R Z5340 u90 90),Z519,Z519⟩,⟨(R u126 Z1546 126),(R (R Z6843 u28 28) u40 40),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7695 u28 28) u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4211⟩,⟨⟨Z774,(R Z5474 u107 107),Z774,Z774⟩,⟨(R u106 Z1758 106),(R Z6990 u52 52),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z3046 121),(R (R (R Z7843 u40 40) u47 47) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4959,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5719 u107 107),Z1082,Z1082⟩,⟨Z2058,(R Z7291 u47 47),Z2058,Z2058⟩,Z3564⟩,⟨⟨(R u71 Z333 71),(R Z5239 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z6725,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2504 u110 110),(R (R Z7562 u52 52) u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3830⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5361 u90 90),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6876 u40 40) u52 52),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z7728 u52 52) u108 108),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4270 u90 90)⟩,⟨⟨(R u76 Z802 76),(R Z5499 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1822,(R Z7058 u28 28),Z1822,Z1822⟩,(R (R Z3123 u108 108) u122 122),(R (R Z4590 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4998 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1115,(R Z5748 u117 117),Z1115,Z1115⟩,⟨(R u106 Z2171 106),(R Z7408 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3633⟩,⟨⟨(R u71 Z369 71),(R Z5264 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,(R Z6762 u52 52),Z1372,Z1372⟩,⟨Z2589,(R Z7591 u28 28),Z2589,Z2589⟩,Z3874⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1658,(R Z6896 u40 40),Z1658,Z1658⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R Z7757 u28 28) u52 52),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩,Z4322⟩,⟨⟨(R u65 Z854 65),Z5606,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1866 u108 108),(R Z7153 u40 40),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3326,(R Z4631 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4702,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z5654 u107 107),Z935,Z935⟩,⟨(R Z1949 u54 54),(R Z7223 u108 108),(R Z1949 u54 54),(R Z1949 u54 54)⟩,Z3424⟩,⟨⟨Z291,(R Z5038 u117 117),Z291,Z291⟩,⟨(R u7 Z1148 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z7510 u52 52),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,Z3737⟩,⟨⟨(R u76 Z467 76),(R Z5303 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u93 Z1487 93),(R Z6829 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2658,(R Z7641 u52 52),Z2658,Z2658⟩,Z4098⟩,⟨⟨(R u71 Z736 71),(R Z5445 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1740 106),(R Z6954 u40 40),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7817 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4940 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5685 u109 109),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u71 Z2007 71),Z7258,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3505⟩,⟨⟨(R u71 Z320 71),(R (R Z5204 u90 90) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6357,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z7530 u28 28),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,Z3789⟩,⟨⟨(R Z545 u107 107),(R Z5345 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1574 u29 29),(R Z6847 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2731,(R Z7708 u108 108),Z2731,Z2731⟩,Z4231⟩,⟨⟨(R Z783 u12 12),(R Z5479 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1787,(R (R Z6998 u28 28) u47 47),Z1787,Z1787⟩,⟨Z3071,(R (R (R Z7849 u47 47) u52 52) u108 108),Z3071,Z3071⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4979,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5725 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2074,(R Z7302 u40 40),Z2074,Z2074⟩,Z3572⟩,⟨⟨(R u7 Z337 7),(R Z5243 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6734,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),(R Z7568 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3837⟩,⟨⟨(R Z620 u29 29),(R Z5367 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1640,(R Z6883 u52 52),Z1640,Z1640⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7734 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z5589 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z7077 u40 40),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R u126 Z3208 126),(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5005,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1121,Z1121⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7434 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3651⟩,⟨⟨(R u1 Z392 1),(R Z5279 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,Z6795,Z1379,Z1379⟩,⟨Z2605,(R (R Z7595 u28 28) u52 52),Z2605,Z2605⟩,Z3878⟩,⟨⟨Z683,(R (R Z5399 u90 90) u117 117),Z683,Z683⟩,⟨(R u1 Z1672 1),Z6900,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2939 57),(R (R Z7762 u28 28) u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4340 u109 109)⟩,⟨⟨(R u20 Z875 20),(R Z5620 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1870 u108 108),(R (R Z7163 u40 40) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3351,(R Z4643 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4715 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R Z5659 u117 117),Z958,Z958⟩,⟨Z1957,Z7240,Z1957,Z1957⟩,Z3430⟩,⟨⟨Z295,Z5045,Z295,Z295⟩,⟨(R u71 Z1163 71),(R (R Z5833 u109 109) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2356 62),Z7515,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3759⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5315 u90 90),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6834 u40 40),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2663,(R Z7687 u52 52),Z2663,Z2663⟩,(R Z4108 u117 117)⟩,⟨⟨(R u71 Z745 71),Z5449,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1749 106),(R Z6961 u28 28),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 Z3021 57),(R (R Z7827 u47 47) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4945 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1047 u29 29),Z5691,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2016 71),(R Z7268 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3519⟩,⟨⟨(R u71 Z325 71),(R Z5214 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z6673 u40 40) u108 108),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7549 u47 47),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3806⟩,⟨⟨(R u76 Z578 76),(R Z5350 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1590 93),(R Z6858 u40 40),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7716 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4247⟩,⟨⟨(R u76 Z790 76),(R (R Z5484 u109 109) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1797,(R Z7020 u52 52),Z1797,Z1797⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,(R Z5730 u109 109),Z1104,Z1104⟩,⟨(R Z2080 u120 120),Z7337,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3613⟩,⟨⟨(R u71 Z361 71),(R Z5250 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z6744 u108 108),Z1341,Z1341⟩,⟨(R u121 Z2542 121),Z7581,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨Z652,(R (R Z5383 u90 90) u107 107),Z652,Z652⟩,⟨Z1649,Z6887,Z1649,Z1649⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7743 u28 28) u40 40),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4291 u90 90)⟩,⟨⟨(R u1 Z827 1),Z5593,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,Z7096,Z1850,Z1850⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5010,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R (R Z5798 u107 107) u117 117),Z1126,Z1126⟩,⟨(R Z2212 u47 47),(R Z7447 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3671⟩,⟨⟨(R u65 Z421 65),(R Z5285 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z6802 u108 108),Z1388,Z1388⟩,⟨(R Z2611 u122 122),(R Z7608 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3882⟩,⟨⟨(R Z701 u110 110),(R Z5406 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1695 65),(R Z6922 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2946 57),(R (R Z7767 u28 28) u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4350⟩,⟨⟨(R u20 Z879 20),(R Z5626 u109 109),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1894,(R (R Z7167 u47 47) u108 108),Z1894,Z1894⟩,Z3359,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4674,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5634 u117 117),Z909,Z909⟩,⟨(R (R Z1923 u109 109) u117 117),Z7204,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3382⟩,⟨⟨Z267,(R Z5029 u109 109),Z267,Z267⟩,⟨(R u7 Z1135 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2264 u12 12) u42 42),Z7490,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3722⟩,⟨⟨(R u65 Z431 65),Z5292,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z6811,Z1393,Z1393⟩,⟨(R Z2635 u52 52),(R (R Z7623 u40 40) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3898⟩,⟨⟨(R u7 Z707 7),(R Z5434 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z6936 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2957 121),(R (R Z7792 u52 52) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4929 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z5675 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1972 u110 110),(R Z7245 u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3469⟩,⟨⟨(R u7 Z304 7),(R Z5195 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5845,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z7520 u52 52),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3776⟩,⟨⟨(R Z515 u12 12),(R Z5321 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6840 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2700,(R (R Z7692 u28 28) u40 40),Z2700,Z2700⟩,Z4195⟩,⟨⟨Z758,Z5458,Z758,Z758⟩,⟨(R u106 Z1755 106),Z6986,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 Z3032 57),(R (R Z7837 u47 47) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4483 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4955,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5703 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z7286 u40 40),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3531⟩,⟨⟨(R u71 Z330 71),Z5220,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R Z6709 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z7559 u40 40) u52 52),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3827⟩,⟨⟨(R u76 Z589 76),(R Z5357 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6867 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7725 u40 40) u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4264 u90 90)⟩,⟨⟨Z798,Z5492,Z798,Z798⟩,⟨(R Z1817 u107 107),(R Z7048 u40 40),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z3119 u122 122),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4995,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5739 u117 117),Z1112,Z1112⟩,⟨(R u57 Z2100 57),Z7400,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3618⟩,⟨⟨(R u71 Z366 71),(R Z5260 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R Z6754 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7588 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3866⟩,⟨⟨Z665,(R (R Z5390 u90 90) u109 109),Z665,Z665⟩,⟨Z1655,Z6892,Z1655,Z1655⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z7751 u28 28) u47 47),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u65 Z849 65),Z5601,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,(R Z7126 u52 52),Z1860,Z1860⟩,(R (R Z3315 u120 120) u127 127),(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4687,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5643 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1942,Z7216,Z1942,Z1942⟩,Z3413⟩,⟨⟨Z287,(R Z5034 u109 109),Z287,Z287⟩,⟨(R u7 Z1143 7),(R Z5818 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2313,(R Z7497 u108 108),Z2313,Z2313⟩,Z3732⟩,⟨⟨Z457,Z5298,Z457,Z457⟩,⟨(R u76 Z1439 76),(R Z6816 u52 52),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2646,(R (R Z7627 u47 47) u108 108),Z2646,Z2646⟩,(R Z4086 u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5439 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1733 u42 42),Z6948,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7809 u40 40) u47 47),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4440 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4935,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z976 20),(R Z5681 u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1990 7),(R Z7250 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3498⟩,⟨⟨(R u7 Z317 7),(R (R Z5200 u90 90) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),(R Z5858 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7527 u28 28) u108 108),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3784⟩,⟨⟨(R u76 Z522 76),(R Z5341 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1553,(R (R Z6844 u28 28) u108 108),Z1553,Z1553⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7696 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4218 u107 107)⟩,⟨⟨Z778,(R Z5475 u107 107),Z778,Z778⟩,⟨Z1761,Z6991,Z1761,Z1761⟩,⟨(R u121 Z3048 121),(R (R (R Z7844 u40 40) u52 52) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4960,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z5720 u107 107),Z1088,Z1088⟩,⟨Z2067,(R Z7292 u52 52),Z2067,Z2067⟩,Z3566⟩,⟨⟨Z334,Z5240,Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z6726 u40 40),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z7564 u47 47) u52 52),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3832⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5364 u90 90) u107 107),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1633,(R (R Z6878 u47 47) u108 108),Z1633,Z1633⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7729 u108 108),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4271 u90 90)⟩,⟨⟨(R u76 Z803 76),Z5501,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1827,(R Z7063 u40 40),Z1827,Z1827⟩,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5000,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1116,(R (R Z5789 u107 107) u109 109),Z1116,Z1116⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z7413 u28 28),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3635⟩,⟨⟨(R u71 Z370 71),Z5266,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z6774 u40 40),Z1373,Z1373⟩,⟨Z2598,(R (R Z7592 u28 28) u40 40),Z2598,Z2598⟩,Z3875⟩,⟨⟨(R Z677 u30 30),(R (R Z5395 u90 90) u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,(R Z6897 u108 108),Z1659,Z1659⟩,⟨(R u57 Z2933 57),(R (R (R Z7759 u28 28) u40 40) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4324⟩,⟨⟨(R u65 Z856 65),(R (R Z5617 u107 107) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1867,(R Z7155 u47 47),Z1867,Z1867⟩,Z3333,(R (R Z4635 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5655 u109 109),Z943,Z943⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z7224 u47 47),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,Z3425⟩,⟨⟨Z292,Z5040,Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z5826 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2320 u61 61),(R Z7512 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3738⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z5305,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u93 Z1490 93),Z6830,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2660,(R (R Z7649 u28 28) u47 47),Z2660,Z2660⟩,Z4100⟩,⟨⟨(R u71 Z739 71),(R Z5446 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1743 106),(R Z6955 u108 108),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z3018,(R (R Z7823 u40 40) u108 108),Z3018,Z3018⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4941 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5687,Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R Z7260 u40 40),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3509⟩,⟨⟨(R u71 Z321 71),(R Z5206 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z6397,Z1222,Z1222⟩,⟨(R (R Z2477 u47 47) u64 64),Z7545,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3801⟩,⟨⟨(R u76 Z573 76),(R Z5346 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u93 Z1580 93),(R Z6851 u40 40),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2735,(R Z7713 u40 40),Z2735,Z2735⟩,Z4234⟩,⟨⟨(R u76 Z785 76),(R Z5481 u109 109),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1788,(R (R Z6999 u28 28) u52 52),Z1788,Z1788⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7851 u52 52) u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4518 u107 107)⟩⟩,⟨⟨⟨Z88,Z4980,Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5726 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2077 u120 120),Z7309,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3574⟩,⟨⟨(R u7 Z339 7),Z5245,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6735,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),(R Z7573 u40 40),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3854⟩,⟨⟨(R u93 Z628 93),(R (R Z5369 u90 90) u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1641,Z6884,Z1641,Z1641⟩,⟨(R u63 Z2836 63),(R (R Z7737 u28 28) u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z5590 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,Z7082,Z1845,Z1845⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5006,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R (R Z5794 u107 107) u109 109),Z1123,Z1123⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7439 u40 40),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3656⟩,⟨⟨(R u1 Z398 1),(R Z5280 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R Z6796 u28 28),Z1381,Z1381⟩,⟨(R Z2607 u122 122),(R Z7596 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3879⟩,⟨⟨Z689,(R Z5401 u90 90),Z689,Z689⟩,⟨(R u65 Z1689 65),Z6904,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2940 57),(R (R (R Z7763 u28 28) u47 47) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4342⟩,⟨⟨(R u20 Z876 20),(R (R Z5621 u107 107) u117 117),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1871,(R (R Z7164 u40 40) u47 47),Z1871,Z1871⟩,Z3352,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4716 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z5661,Z961,Z961⟩,⟨Z1962,Z7241,Z1962,Z1962⟩,Z3445⟩,⟨⟨Z296,(R Z5047 u117 117),Z296,Z296⟩,⟨(R u71 Z1165 71),Z5838,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2358 62),Z7516,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3760⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5316 u90 90),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6835 u108 108),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2664,(R Z7688 u28 28),Z2664,Z2664⟩,Z4114⟩,⟨⟨(R u71 Z746 71),(R Z5450 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,Z6965,Z1750,Z1750⟩,⟨(R u57 Z3022 57),(R (R Z7828 u52 52) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4946 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1051 93),Z5693,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2018 71),(R Z7275 u47 47),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3525⟩,⟨⟨(R u71 Z326 71),Z5215,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1232 u120 120),(R (R Z6677 u40 40) u47 47),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2488,(R Z7550 u52 52),Z2488,Z2488⟩,Z3808⟩,⟨⟨(R u76 Z580 76),(R Z5352 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1591 93),(R Z6860 u47 47),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7717,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4248⟩,⟨⟨(R u76 Z791 76),(R Z5486 u109 109),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1813 u107 107),(R Z7024 u47 47),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3104,Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5732,Z1105,Z1105⟩,⟨(R Z2081 u120 120),(R (R Z7357 u28 28) u40 40),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3614⟩,⟨⟨(R u71 Z362 71),Z5253,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1353,(R Z6745 u47 47),Z1353,Z1353⟩,⟨(R u121 Z2547 121),(R Z7583 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨Z653,(R (R Z5384 u90 90) u107 107),Z653,Z653⟩,⟨Z1650,Z6888,Z1650,Z1650⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7744 u28 28) u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5594 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,(R Z7097 u28 28),Z1851,Z1851⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5021 u107 107) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,(R Z5800 u107 107),Z1127,Z1127⟩,⟨Z2247,(R (R Z7450 u28 28) u47 47),Z2247,Z2247⟩,Z3672⟩,⟨⟨(R u65 Z422 65),(R Z5286 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z6803 u47 47),Z1389,Z1389⟩,⟨(R Z2612 u122 122),(R Z7613 u40 40),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3883⟩,⟨⟨(R Z702 u110 110),(R (R Z5408 u90 90) u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1698 65),Z6926,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2947 57),(R (R Z7768 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4354 u117 117)⟩,⟨⟨(R u20 Z880 20),(R Z5627 u109 109),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R Z1919 u109 109),(R Z7192 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3372,(R Z4658 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4679 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5636,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,Z7208,Z1924,Z1924⟩,Z3384⟩,⟨⟨Z268,(R Z5030 u109 109),Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5809 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7491 u28 28),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3725⟩,⟨⟨Z436,Z5293,Z436,Z436⟩,⟨(R u76 Z1426 76),(R Z6813 u40 40),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2638 u52 52),(R (R Z7624 u40 40) u47 47),(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5435 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6940,Z1706,Z1706⟩,⟨(R u121 Z2961 121),(R Z7798 u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4930,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R Z5676 u107 107) u117 117),Z969,Z969⟩,⟨(R Z1974 u110 110),(R Z7246 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3471⟩,⟨⟨(R u7 Z306 7),(R Z5196 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5848 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2449 u107 107) u109 109),Z7521,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3778⟩,⟨⟨(R Z517 u12 12),(R Z5322 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 Z1541 126),(R Z6841 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2706,(R (R Z7693 u28 28) u108 108),Z2706,Z2706⟩,Z4203⟩,⟨⟨Z762,Z5462,Z762,Z762⟩,⟨(R u106 Z1756 106),(R Z6987 u40 40),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u57 Z3033 57),(R Z7841 u47 47),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4957 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z5717 u107 107) u109 109),Z1077,Z1077⟩,⟨Z2024,(R (R Z7287 u47 47) u108 108),Z2024,Z2024⟩,Z3534⟩,⟨⟨(R u71 Z331 71),Z5235,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),Z6713,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7560 u40 40),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3828⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5358 u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6874 u40 40) u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z7726 u40 40),Z2825,Z2825⟩,(R Z4266 u90 90)⟩,⟨⟨Z799,(R Z5495 u117 117),Z799,Z799⟩,⟨Z1818,(R Z7050 u47 47),Z1818,Z1818⟩,(R (R Z3120 u108 108) u122 122),Z4546⟩⟩,⟨⟨⟨Z141,Z4996,Z141,Z141⟩,⟨Z1113,Z5741,Z1113,Z1113⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7404,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3619⟩,⟨⟨(R u71 Z367 71),Z5261,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),(R Z6759 u40 40),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2585 u54 54),(R Z7589 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3868⟩,⟨⟨Z667,(R (R Z5391 u90 90) u109 109),Z667,Z667⟩,⟨Z1656,Z6893,Z1656,Z1656⟩,⟨(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56),(R (R Z7752 u28 28) u52 52),(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56),(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56)⟩,Z4318⟩,⟨⟨(R u65 Z851 65),Z5602,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1863,(R (R Z7132 u28 28) u40 40),Z1863,Z1863⟩,Z3319,(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5645,Z917,Z917⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z7217 u28 28),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,Z3415⟩,⟨⟨Z288,Z5036,Z288,Z288⟩,⟨(R u7 Z1145 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z7499 u52 52),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,Z3733⟩,⟨⟨(R Z461 u12 12),(R Z5299 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6819 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2648,(R (R Z7628 u52 52) u108 108),Z2648,Z2648⟩,(R Z4087 u107 107)⟩,⟨⟨(R u7 Z722 7),Z5441,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u42 42),Z6952,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7810 u40 40) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4443⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4937 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z982 20),(R Z5682 u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1993 7),(R (R Z7252 u28 28) u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3500⟩,⟨⟨(R u71 Z318 71),(R Z5201 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5864 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z7528 u28 28) u47 47),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3786⟩,⟨⟨(R u76 Z525 76),(R (R Z5343 u90 90) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u63 Z1560 63),(R (R Z6845 u28 28) u47 47),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7703 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4223 u109 109)⟩,⟨⟨(R Z779 u12 12),(R Z5476 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1767,(R Z6995 u28 28),Z1767,Z1767⟩,⟨(R u121 Z3059 121),(R (R (R Z7846 u40 40) u47 47) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4962 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R (R Z5721 u107 107) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2069,Z7293,Z2069,Z2069⟩,Z3568⟩,⟨⟨(R u7 Z335 7),Z5241,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6731,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2507,(R Z7565 u47 47),Z2507,Z2507⟩,Z3833⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5365 u90 90) u109 109),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1634,(R (R Z6879 u52 52) u108 108),Z1634,Z1634⟩,⟨(R u56 Z2831 56),(R Z7731 u47 47),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z808,(R Z5504 u117 117),Z808,Z808⟩,⟨Z1833,Z7068,Z1833,Z1833⟩,(R u126 Z3201 126),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5003 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1118,(R (R Z5790 u107 107) u109 109),Z1118,Z1118⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z7418 u40 40),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3642⟩,⟨⟨Z386,(R (R Z5277 u107 107) u109 109),Z386,Z386⟩,⟨Z1375,(R Z6788 u40 40),Z1375,Z1375⟩,⟨Z2599,(R (R Z7593 u28 28) u108 108),Z2599,Z2599⟩,Z3876⟩,⟨⟨Z679,(R Z5397 u90 90),Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z6898 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2935 57),(R (R (R Z7760 u28 28) u40 40) u47 47),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4326⟩,⟨⟨Z859,(R Z5618 u107 107),Z859,Z859⟩,⟨(R Z1868 u108 108),(R Z7156 u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3335,(R (R Z4636 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4713 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z954,Z5656,Z954,Z954⟩,⟨Z1951,(R Z7233 u40 40),Z1951,Z1951⟩,Z3427⟩,⟨⟨Z293,Z5042,Z293,Z293⟩,⟨(R u71 Z1158 71),(R (R Z5828 u109 109) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2321 u47 47) u61 61),Z7513,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3739⟩,⟨⟨(R u106 Z473 106),(R Z5308 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6831,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2661,(R (R Z7650 u28 28) u52 52),Z2661,Z2661⟩,Z4102⟩,⟨⟨(R u71 Z740 71),Z5447,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,(R Z6957 u52 52),Z1744,Z1744⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7824 u40 40) u47 47),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4943 u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),Z5688,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2012 71),(R Z7262 u47 47),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3512⟩,⟨⟨(R u71 Z322 71),Z5210,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R Z6521 u47 47),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R Z7547 u40 40),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,Z3803⟩,⟨⟨(R u76 Z574 76),(R Z5347 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1581 93),(R Z6853 u47 47),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7714 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4239 u117 117)⟩,⟨⟨Z787,(R Z5482 u109 109),Z787,Z787⟩,⟨Z1790,Z7003,Z1790,Z1790⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4519 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5727 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2078,(R Z7315 u40 40),Z2078,Z2078⟩,Z3575⟩,⟨⟨(R u7 Z340 7),Z5247,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1312 u28 28),Z6737,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2535 121),(R Z7578 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3858⟩,⟨⟨(R u93 Z631 93),(R Z5371 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1642,Z6885,Z1642,Z1642⟩,⟨(R u63 Z2842 63),(R (R Z7738 u28 28) u47 47),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨(R u1 Z823 1),Z5591,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,Z7084,Z1847,Z1847⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5007,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R Z5796 u107 107),Z1124,Z1124⟩,⟨Z2198,(R Z7442 u52 52),Z2198,Z2198⟩,Z3665⟩,⟨⟨(R u65 Z415 65),(R (R Z5281 u107 107) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z6799,Z1384,Z1384⟩,⟨(R Z2608 u122 122),(R Z7602 u47 47),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3880⟩,⟨⟨Z692,(R Z5403 u90 90),Z692,Z692⟩,⟨(R u65 Z1692 65),Z6905,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2941 57),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4343⟩,⟨⟨(R u20 Z877 20),(R Z5623 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1879,(R (R Z7165 u40 40) u52 52),Z1879,Z1879⟩,Z3353,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4921 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R (R Z5672 u107 107) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,Z7242,Z1963,Z1963⟩,Z3451⟩,⟨⟨Z297,Z5049,Z297,Z297⟩,⟨(R u71 Z1167 71),(R Z5839 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2362 62),(R Z7517 u40 40),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3762⟩,⟨⟨(R u106 Z484 106),(R (R Z5318 u90 90) u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6836 u47 47),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2665,(R Z7689 u28 28),Z2665,Z2665⟩,Z4115⟩,⟨⟨(R u71 Z748 71),Z5452,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,(R Z6972 u28 28),Z1751,Z1751⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7831 u47 47),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4948 u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1054 93),(R Z5694 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2019 71),(R Z7276 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3527⟩,⟨⟨(R u71 Z327 71),Z5216,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z6681 u40 40) u52 52),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2489,(R Z7553 u108 108),Z2489,Z2489⟩,Z3809⟩,⟨⟨(R u76 Z583 76),(R (R Z5354 u90 90) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1604 u127 127),(R Z6861 u52 52),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2815 126),(R Z7718 u40 40),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4254 u90 90)⟩,⟨⟨(R u76 Z795 76),Z5488,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1814,(R (R Z7031 u47 47) u108 108),Z1814,Z1814⟩,Z3106,Z4528⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4991,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,Z5733,Z1106,Z1106⟩,⟨(R Z2082 u120 120),(R (R Z7359 u28 28) u47 47),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3615⟩,⟨⟨(R u71 Z363 71),(R Z5254 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,Z6750,Z1355,Z1355⟩,⟨(R u121 Z2548 121),(R Z7584 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨Z654,(R (R Z5385 u90 90) u107 107),Z654,Z654⟩,⟨Z1652,Z6889,Z1652,Z1652⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7746 u28 28) u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R u65 Z843 65),Z5596,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,(R Z7102 u40 40),Z1854,Z1854⟩,(R u126 Z3302 126),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5024 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R Z5802 u107 107),Z1128,Z1128⟩,⟨Z2248,(R Z7456 u40 40),Z2248,Z2248⟩,Z3675⟩,⟨⟨(R u65 Z424 65),(R Z5287 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z6804 u52 52),Z1390,Z1390⟩,⟨Z2613,(R Z7614 u108 108),Z2613,Z2613⟩,Z3884⟩,⟨⟨(R Z703 u110 110),(R Z5410 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1700 65),(R Z6927 u40 40),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7780 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4362⟩,⟨⟨Z882,(R (R Z5628 u109 109) u117 117),Z882,Z882⟩,⟨(R Z1920 u117 117),(R Z7197 u40 40),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3373,(R Z4659 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4680 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5639 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R Z7210 u40 40),Z1931,Z1931⟩,Z3385⟩,⟨⟨Z269,(R Z5031 u109 109),Z269,Z269⟩,⟨(R u7 Z1139 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2268 u12 12) u42 42),Z7494,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3729⟩,⟨⟨Z440,(R Z5294 u117 117),Z440,Z440⟩,⟨Z1427,(R Z6814 u108 108),Z1427,Z1427⟩,⟨Z2643,(R (R Z7625 u40 40) u52 52),Z2643,Z2643⟩,Z4062⟩,⟨⟨(R u7 Z713 7),Z5436,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R Z6941 u40 40),Z1712,Z1712⟩,⟨(R u121 Z2962 121),(R Z7801 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4931,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R Z5678 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1975 u110 110),Z7247,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3472⟩,⟨⟨(R u7 Z308 7),(R Z5197 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R Z5853 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z7524 u28 28),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3780⟩,⟨⟨(R Z518 u12 12),(R (R Z5323 u90 90) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1542 126),(R Z6842 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2713 u120 120),(R (R Z7694 u28 28) u47 47),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4206⟩,⟨⟨Z773,(R (R Z5473 u107 107) u109 109),Z773,Z773⟩,⟨Z1757,(R Z6989 u47 47),Z1757,Z1757⟩,⟨(R u57 Z3034 57),(R Z7842 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4958 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5718 u107 107),Z1079,Z1079⟩,⟨Z2057,(R (R Z7290 u47 47) u52 52),Z2057,Z2057⟩,Z3563⟩,⟨⟨(R u71 Z332 71),(R Z5238 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6720,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z7561 u47 47) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3829⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5359 u90 90) u117 117),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z6875 u40 40) u47 47),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 Z2826 56),(R (R Z7727 u47 47) u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4267 u90 90)⟩,⟨⟨Z800,Z5497,Z800,Z800⟩,⟨Z1820,Z7054,Z1820,Z1820⟩,(R (R Z3121 u108 108) u122 122),Z4548⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4997,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,Z5745,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7406 u40 40),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3620⟩,⟨⟨(R u71 Z368 71),Z5262,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R Z6761 u47 47),Z1369,Z1369⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7590 u28 28),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3873⟩,⟨⟨Z670,(R (R Z5392 u90 90) u109 109),Z670,Z670⟩,⟨Z1657,Z6894,Z1657,Z1657⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R Z7756 u28 28) u47 47),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,Z4319⟩,⟨⟨(R u65 Z853 65),(R Z5604 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1865 u108 108),(R Z7147 u40 40),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3324,(R Z4628 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4695 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R Z5648 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z7222 u40 40),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,Z3422⟩,⟨⟨Z290,Z5037,Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z5821 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z7507 u40 40),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,Z3735⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z5301,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u93 Z1485 93),Z6823,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2649,(R Z7633 u28 28),Z2649,Z2649⟩,(R Z4091 u109 109)⟩,⟨⟨(R u71 Z733 71),Z5443,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1736 u42 42),Z6953,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7813 u52 52) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4446⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4939 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5683 u109 109) u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R (R Z7254 u28 28) u47 47),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3503⟩,⟨⟨(R u71 Z319 71),(R Z5202 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),(R Z6337 u47 47),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2454,(R (R Z7529 u28 28) u52 52),Z2454,Z2454⟩,Z3787⟩,⟨⟨Z531,(R (R Z5344 u90 90) u109 109),Z531,Z531⟩,⟨(R u63 Z1571 63),(R (R Z6846 u28 28) u52 52),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7705,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4227⟩,⟨⟨(R Z780 u12 12),(R (R Z5477 u107 107) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1773,(R (R Z6996 u28 28) u40 40),Z1773,Z1773⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7848 u40 40) u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4964,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5723 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2071,(R Z7297 u28 28),Z2071,Z2071⟩,Z3570⟩,⟨⟨(R u7 Z336 7),Z5242,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6733,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2509 57),(R Z7566 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3835⟩,⟨⟨Z599,(R Z5366 u90 90),Z599,Z599⟩,⟨Z1637,(R (R Z6881 u47 47) u52 52),Z1637,Z1637⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7732 u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z811,Z5587,Z811,Z811⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z7072 u28 28),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u126 Z3203 126),(R Z4595 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5004 u109 109),Z194,Z194⟩,⟨Z1119,(R (R Z5791 u107 107) u109 109),Z1119,Z1119⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z7428,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3647⟩,⟨⟨(R u1 Z389 1),(R Z5278 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R Z6791 u52 52),Z1376,Z1376⟩,⟨Z2602,(R (R Z7594 u28 28) u47 47),Z2602,Z2602⟩,Z3877⟩,⟨⟨Z680,(R Z5398 u90 90),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z6899 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2936 57),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4334 u107 107)⟩,⟨⟨Z864,(R Z5619 u107 107),Z864,Z864⟩,⟨(R Z1869 u108 108),(R Z7158 u40 40),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3341,(R Z4642 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4714 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z5658,Z956,Z956⟩,⟨Z1954,(R Z7238 u28 28),Z1954,Z1954⟩,Z3428⟩,⟨⟨Z294,(R Z5043 u117 117),Z294,Z294⟩,⟨(R u71 Z1161 71),(R Z5830 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2351 62),Z7514,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3756⟩,⟨⟨(R u76 Z477 76),(R Z5314 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6832,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2662,Z7661,Z2662,Z2662⟩,(R Z4107 u117 117)⟩,⟨⟨(R u71 Z742 71),Z5448,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1746 106),Z6958,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z3020 57),(R (R Z7825 u40 40) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4944 u90 90) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5689 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R Z7263 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3517⟩,⟨⟨(R u71 Z324 71),(R Z5213 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6529,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z7548 u108 108),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,Z3805⟩,⟨⟨(R u76 Z575 76),(R (R Z5348 u90 90) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1585,(R Z6854 u52 52),Z1585,Z1585⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7715 u47 47),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4246⟩,⟨⟨Z788,(R Z5483 u109 109),Z788,Z788⟩,⟨Z1792,(R Z7007 u52 52),Z1792,Z1792⟩,(R (R Z3094 u28 28) u64 64),(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4983 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5728 u109 109) u117 117),Z1103,Z1103⟩,⟨(R Z2079 u120 120),(R Z7322 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3611⟩,⟨⟨(R u7 Z342 7),(R Z5249 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6743 u40 40),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2541 121),Z7580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1643,Z6886,Z1643,Z1643⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7741 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4290 u90 90)⟩,⟨⟨(R u1 Z825 1),Z5592,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1848,(R Z7090 u40 40),Z1848,Z1848⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z5797 u107 107),Z1125,Z1125⟩,⟨Z2204,(R Z7444 u28 28),Z2204,Z2204⟩,Z3670⟩,⟨⟨(R u65 Z418 65),(R Z5283 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z6801 u40 40),Z1386,Z1386⟩,⟨(R Z2610 u122 122),Z7605,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3881⟩,⟨⟨(R Z700 u110 110),(R (R Z5404 u90 90) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),Z6918,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2945 57),(R (R (R Z7766 u28 28) u47 47) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4346⟩,⟨⟨(R u20 Z878 20),(R Z5625 u109 109),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1893,(R Z7166 u40 40),Z1893,Z1893⟩,Z3355,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4922,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5673 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R Z7243 u40 40),Z1966,Z1966⟩,Z3456⟩,⟨⟨Z298,(R Z5052 u117 117),Z298,Z298⟩,⟨(R u71 Z1169 71),Z5841,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2364 62),(R Z7518 u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3763⟩,⟨⟨Z493,(R (R Z5319 u90 90) u109 109),Z493,Z493⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6837 u52 52),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2694,(R Z7690 u28 28),Z2694,Z2694⟩,(R Z4191 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5456 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1752 106),Z6976,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7832 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4950 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1060 93),Z5696,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),(R (R Z7283 u40 40) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3528⟩,⟨⟨(R u71 Z328 71),Z5217,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z6689 u47 47) u108 108),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2490,(R (R Z7557 u40 40) u108 108),Z2490,Z2490⟩,Z3823⟩,⟨⟨(R u76 Z584 76),(R (R Z5355 u90 90) u109 109),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1606,(R Z6864 u40 40),Z1606,Z1606⟩,⟨(R u126 Z2816 126),(R (R Z7723 u40 40) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4262 u90 90)⟩,⟨⟨(R u76 Z796 76),Z5489,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1815 u107 107),(R Z7035 u47 47),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3115,Z4530⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4993 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5734 u117 117),Z1108,Z1108⟩,⟨Z2083,(R (R Z7392 u47 47) u108 108),Z2083,Z2083⟩,Z3616⟩,⟨⟨(R u71 Z364 71),Z5256,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z6751,Z1358,Z1358⟩,⟨Z2560,(R Z7586 u52 52),Z2560,Z2560⟩,Z3863⟩,⟨⟨Z657,(R (R (R Z5386 u90 90) u107 107) u117 117),Z657,Z657⟩,⟨Z1653,Z6890,Z1653,Z1653⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7749 u28 28) u40 40),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5599 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,Z7112,Z1856,Z1856⟩,(R u126 Z3303 126),(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5025 u107 107) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z5803 u107 107) u117 117),Z1129,Z1129⟩,⟨Z2250,(R Z7471 u47 47),Z2250,Z2250⟩,Z3677⟩,⟨⟨(R u65 Z427 65),(R (R Z5288 u109 109) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z6807,Z1391,Z1391⟩,⟨Z2632,(R Z7615 u47 47),Z2632,Z2632⟩,Z3885⟩,⟨⟨(R Z704 u110 110),(R (R Z5413 u90 90) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1701 65),(R Z6929 u47 47),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),(R Z7785 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4363⟩,⟨⟨Z884,(R Z5630 u109 109),Z884,Z884⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z7199 u47 47),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3375,Z4666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28185 ok28185)
