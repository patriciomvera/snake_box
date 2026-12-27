import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33579 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 882806693175001126) (lf 155653)) (node (lf 8338730055520019054755) (lf 1116987273641623596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745161) (lf 16846143605) (lf 57730333745161) (lf 57730333745161)) (node (lf 909415) (lf 909817289648668680) (lf 909415) (lf 909415))) (node (node (lf 112710479126669) (lf 125351036878859) (lf 972881985465417790) (lf 112710479126669)) (node (lf 97318390292621) (lf 136347495612468) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 1130496975025029142) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445854497302812229816) (lf 6493920523659648335884) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312403) (lf 9060565076) (lf 1071978771601277016) (lf 10537312403)) (node (lf 1387172460461703204) (lf 918839884214009920) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123160269373598) (lf 1130507971483648042) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277083) (lf 936845489448812564) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939732) (lf 8486421093999130017820) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 1117004865827684428) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643271) (lf 130855843307630) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473749) (lf 122058139975706) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335435) (lf 774704900767711243) (lf 7969885243834116915238) (lf 1335435)) (node (lf 1368103) (lf 1026915280154820652) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 138001997414408) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657385143260479536) (lf 114360618139656) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1187975) (lf 1026922976333217803) (lf 1044946176573243466) (lf 1187975)) (node (lf 8707709974640019669132) (lf 7527136375461634375738) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119860928987282) (lf 1103490770692259866) (lf 119860928987282) (lf 119860928987282)) (node (lf 1941693) (lf 6272586616372495335436) (lf 1941693) (lf 1941693))) (node (node (lf 101165808402580) (lf 119853881704459) (lf 101165808402580) (lf 101165808402580)) (node (lf 1414164371814629402) (lf 8412724209487914467392) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345490593) (lf 1071953476190060592) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260715) (lf 1071971070456479764) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 1008892085552283676) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 7114244180) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 882782497342062600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 114361558630432) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 85769020735499) (lf 122059750719530) (lf 11074117765)) (node (lf 7046750217) (lf 1026926274868150324) (lf 7046750217) (lf 7046750217)) (node (lf 121509793849541) (lf 693631316280950796) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023635) (lf 127555697704968) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 1026926274868150283) (lf 7969885257028256448574) (lf 2214731789)) (node (lf 16040468655) (lf 8043699252721969889338) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 1130512368859136032) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 999892585160196108) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 774704903452196892) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 125351037141064) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 138003609010238) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 7305658333195195957270) (lf 3359035) (lf 3359035))) (node (node (lf 10625756967207516225552) (lf 8043618180232095678508) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042021381) (lf 1008926169741606998) (lf 55531042021381) (lf 55531042021381)) (node (lf 8121032777) (lf 720658405899026440) (lf 8121032777) (lf 8121032777)) (node (lf 3457387) (lf 7231916400593078714404) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138699) (lf 1035922481355735084) (lf 999906881227489328) (lf 1138699)) (node (lf 6862972516324592599178) (lf 1026932871938015284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1130485979774369812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16645021926) (lf 122059078811656) (lf 16645021926) (lf 16645021926))) (node (node (lf 10403094675) (lf 112155823800331) (lf 1071971073677705284) (lf 10403094675)) (node (lf 864788446912544912) (lf 9150593969139103825978) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 1130496976098770982) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 999910177346502668) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 8264979100320919928860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144299262110) (lf 125351439925320) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 125909316706469) (lf 138002669551686) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 999906879482658838) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 1026915279751938092) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1026940568922259546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742821) (lf 747685501624123400) (lf 7315742821) (lf 7315742821)) (node (lf 3375481) (lf 8560172045895129923620) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 3473791) (lf 972878685722574886) (lf 548883)) (node (lf 3557138469) (lf 1035922479141011500) (lf 3557138469) (lf 3557138469)) (node (lf 50033081294923) (lf 137999044263944) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960527) (lf 765703198936973320) (lf 7449960527) (lf 7449960527))) (node (node (lf 112711552966797) (lf 7113965579) (lf 891820490707484740) (lf 112711552966797)) (node (lf 130303739125925) (lf 119853881704500) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912791199888) (lf 1130512368188047382) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056379) (lf 7305577262904345001996) (lf 2056379) (lf 2056379))) (node (node (lf 5838659603) (lf 119852807929867) (lf 5838659603) (lf 5838659603)) (node (lf 4228276247) (lf 1035933474257272896) (lf 4228276247) (lf 4228276247)) (node (lf 1843297) (lf 138002669322282) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 114361558532116) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 85769021194268) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 981896876067078220) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777063) (lf 138004280361064) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424599) (lf 122059750588442) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 85770967253020) (lf 1044949473900167206) (lf 1597603)) (node (lf 3154436131) (lf 864793387331960884) (lf 3154436131) (lf 3154436131)) (node (lf 981897982156300426) (lf 16846028808) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958547) (lf 891809487940616200) (lf 958547) (lf 958547))) (node (node (lf 1302667) (lf 102263641948218) (lf 130855843856494) (lf 1302667)) (node (lf 3288719399) (lf 8265006138411358617658) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 138002669191194) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 25636487230) (lf 936833394283855884) (lf 25636487230) (lf 25636487230))) (node (node (lf 118759605141654) (lf 1035951068658057312) (lf 118759605141654) (lf 118759605141654)) (node (lf 105016045559963) (lf 1026926275271098432) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622460577) (lf 138001998348358) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457325) (lf 936833394954944534) (lf 3457325) (lf 3457325))) (node (node (lf 14966841503) (lf 864785690750517292) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 1035947767908483156) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 972854491231649800) (lf 8121032807) (lf 8121032807)) (node (lf 3391845) (lf 8560172043696106668064) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 94561490010123) (lf 114361558761520) (lf 13221798021)) (node (lf 7046832137) (lf 112155286896692) (lf 7046832137) (lf 7046832137)) (node (lf 121510062301381) (lf 1130494775330652172) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056371) (lf 114361960480776) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 1116998268757737483) (lf 1044949475510779966) (lf 3288604689)) (node (lf 12819226791) (lf 1026922976333430842) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 1130534359092019232) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 8560081960708442816524) (lf 3514795) (lf 3514795))) (node (node (lf 6862900449933387776138) (lf 774704904928591900) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 119852807929928) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 7231916392896497319958) (lf 3506491) (lf 3506491))) (node (node (lf 123705863954589) (lf 7527136367765052981292) (lf 123705863954589) (lf 123705863954589)) (node (lf 125358017388738) (lf 1026943867054456918) (lf 125358017388738) (lf 125358017388738)) (node (lf 16644907236) (lf 882787994900283400) (lf 16644907236) (lf 16644907236)) (node (lf 3375473) (lf 8560081973902582349860) (lf 3375473) (lf 3375473)))) (node (node (node (lf 614411) (lf 1116987273641295883) (lf 999907980739133488) (lf 614411)) (node (lf 837765199679471754) (lf 5772050484) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731143) (lf 1130500273425743892) (lf 7449731143) (lf 7449731143)) (node (lf 206716307144792) (lf 118761215164424) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12013723795) (lf 1026932874287022156) (lf 972891882009591878) (lf 12013723795)) (node (lf 105564995960976) (lf 918839882200711232) (lf 105564995960976) (lf 105564995960976)) (node (lf 9224371956933029609626) (lf 138001058676774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 828752501322055700) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 8043645193033766928412) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935485086) (lf 136347495776328) (lf 105565935485086) (lf 105565935485086)) (node (lf 9003074085041039229124) (lf 1103509465343000646) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162443) (lf 936859783234404374) (lf 3162443) (lf 3162443))) (node (node (lf 6644097059) (lf 8043699245025388494892) (lf 6644097059) (lf 6644097059)) (node (lf 126457193447558) (lf 8486529217773582450784) (lf 126457193447558) (lf 126457193447558)) (node (lf 893005) (lf 891800691847462920) (lf 893005) (lf 893005)) (node (lf 3473785) (lf 972891879727890468) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 94567060045835) (lf 7969849215037097885734) (lf 1138821)) (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 137999849668616) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 882796790993436680) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980976582794) (lf 102263641669690) (lf 1044942878038360132) (lf 7527046286980976582794)) (node (lf 103915728511117) (lf 123152416636980) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1130491477735243802) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 999880490532110348) (lf 2056413) (lf 2056413))) (node (node (lf 14563860629) (lf 126450683002891) (lf 14563860629) (lf 14563860629)) (node (lf 170428463464470) (lf 1035933474257289280) (lf 170428463464470) (lf 170428463464470)) (node (lf 193520556769312) (lf 138001058758704) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178785) (lf 7969876226739257507860) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 85769021210652) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 1026932872340865100) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 127008828350631) (lf 666609712007053320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 828753601639006240) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 85770967351324) (lf 1044957170481561638) (lf 2483101701)) (node (lf 126455045701766) (lf 1035930175722176564) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 16443490312) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666395640378834994) (lf 122057602236424) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1433735) (lf 105562176553024) (lf 127558248497256) (lf 1433735)) (node (lf 4228243499) (lf 9150449853951027707962) (lf 4228243499) (lf 4228243499)) (node (lf 1540279456911474758) (lf 1130493677161185312) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 17249018049) (lf 936836692818788364) (lf 17249018049) (lf 17249018049))) (node (node (lf 50029725442067) (lf 1117015860944044043) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911211163) (lf 112155958018120) (lf 105015911211163) (lf 105015911211163)) (node (lf 9445746397716005191840) (lf 130854232694894) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424565) (lf 7231844335302459260950) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293663) (lf 981879282806980652) (lf 53330676293663) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 1035951066443415636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047274569) (lf 720657306387382280) (lf 7047274569) (lf 7047274569)) (node (lf 3539301) (lf 828753601907441700) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 864785690750451723) (lf 1071957878195994672) (lf 319495)) (node (lf 58827831877675) (lf 123151745351732) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 1130511268005314572) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056518695862450) (lf 891820483057057800) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879587985) (lf 119852807815179) (lf 936857587298123844) (lf 11879587985)) (node (lf 1450033) (lf 1035930175722405946) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 138001058660388) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 122058139861004) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 981870486713958428) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 7114244168) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731139018789) (lf 1130522266879852612) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 114361558548502) (lf 3408193) (lf 3408193))) (node (node (lf 15100813469) (lf 8265006130714777223212) (lf 15100813469) (lf 15100813469)) (node (lf 1026932878448541828) (lf 1035953265466703958) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076801067) (lf 122055857192968) (lf 61030076801067) (lf 61030076801067)) (node (lf 3482023) (lf 114361558663204) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1663115) (lf 4832264203) (lf 1044949474571255856) (lf 1663115)) (node (lf 24741897609229) (lf 126450682986548) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 114359142359060) (lf 16040730831) (lf 16040730831)) (node (lf 136905775456441) (lf 1044953867785797640) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 1117004865827602443) (lf 999917877820325958) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1008911876090298432) (lf 3959857203) (lf 3959857203)) (node (lf 14832853149) (lf 1130514568285077542) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 6494001592850987663380) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230797) (lf 864776897476165660) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028272) (lf 1035940071327039564) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041038983332) (lf 138002669584458) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375437) (lf 999917874599100438) (lf 3375437) (lf 3375437))) (node (node (lf 11476967587) (lf 918828889097732140) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 1117015860944126048) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 122056528363528) (lf 7315497005) (lf 7315497005)) (node (lf 3219847) (lf 8560262117887677497380) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 112159246352395) (lf 936856485773213734) (lf 1138823)) (node (lf 1026915284114751620) (lf 8412724198492798189612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 138001460477960) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449944113) (lf 972868784883023880) (lf 7449944113) (lf 7449944113))) (node (node (lf 647185) (lf 102260353220619) (lf 1044943977549987910) (lf 647185)) (node (lf 6936768500368374268044) (lf 1117018059967332404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933395) (lf 1130500273828397082) (lf 5704933395) (lf 5704933395)) (node (lf 2105565) (lf 6493929530858903093260) (lf 2105565) (lf 2105565))) (node (node (lf 12416458901) (lf 1008926169741606923) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 8412697187890150195264) (lf 1531963) (lf 1531963)) (node (lf 141302345490649) (lf 1130514568956166192) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424553) (lf 999907978860085268) (lf 3424553) (lf 3424553))) (node (node (lf 10805829783) (lf 981870487788011548) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 119852807929940) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 738667307118723080) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 7231916398394055458848) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 981870486713761803) (lf 114361558712362) (lf 4630618117)) (node (lf 2617548809) (lf 105558753935412) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082885) (lf 138004682096648) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 108863999754248) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 105562176667712) (lf 936856487383826494) (lf 1695919)) (node (lf 7449600047) (lf 1008908577555415098) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 138001058627616) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 7305658327697637818380) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 1117019159478976523) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9224227824150619963546) (lf 1117004865827602504) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859683) (lf 1130514569895690302) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 8560009908611962896406) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808796176) (lf 1116987273641361452) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 125351439925332) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032805) (lf 114359141564424) (lf 8121032805) (lf 8121032805)) (node (lf 3457383) (lf 8560036937906308562980) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 94567060389932) (lf 8560145030894435418160) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 136347495497780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8117504253868195217548) (lf 114358605488140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958517) (lf 122058944577544) (lf 958517) (lf 958517))) (node (node (lf 1543675923) (lf 126452897726536) (lf 936859786321412164) (lf 1543675923)) (node (lf 532529) (lf 981886980462428218) (lf 532529) (lf 532529)) (node (lf 190221619118106) (lf 1130514568150859812) (lf 190221619118106) (lf 190221619118106)) (node (lf 3195149) (lf 7305793435686459179020) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 7084387479601361141788) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 1026943867054456904) (lf 516155) (lf 516155)) (node (lf 107598678076771388835266596) (lf 1130534361507938372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 999903580947726358) (lf 3522881) (lf 3522881))) (node (node (lf 15100813457) (lf 94563637723180) (lf 15100813457) (lf 15100813457)) (node (lf 47834058006599) (lf 8412724223781565628506) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355938164705535279146) (lf 891797393312530440) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3424627) (lf 1071957877390688292) (lf 3424627) (lf 3424627)))) (node (node (node (lf 81000833945388945089052676) (lf 9060401204) (lf 8781623053369664536624) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 123151745466420) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 1130488178931875862) (lf 14966972615) (lf 14966972615)) (node (lf 141303956054201) (lf 5903624713299868942348) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46732801122309) (lf 123154362794068) (lf 1071975472529522776) (lf 46732801122309)) (node (lf 417811) (lf 918839882737614912) (lf 417811) (lf 417811)) (node (lf 123710025195727) (lf 1071947978631921702) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 999890386673778708) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 1026906483658915868) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 1008918473160179788) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 14899871861) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 7305649328194964455450) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 1008900880974118956) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 137998105485324) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307430383788) (lf 101166075904008) (lf 130307430383788) (lf 130307430383788)) (node (lf 3441021) (lf 936845490656772134) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 891813892429758502) (lf 286725)) (node (lf 1351717) (lf 981879282807259180) (lf 1351717) (lf 1351717)) (node (lf 12101532535098123534404) (lf 134699569741832) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 909391) (lf 114360215437320) (lf 909391) (lf 909391))) (node (node (lf 95118293049477) (lf 126452897726516) (lf 122058542874686) (lf 95118293049477)) (node (lf 130304007577771) (lf 1008926169741606964) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556881) (lf 1130500273559961622) (lf 123709085556881) (lf 123709085556881)) (node (lf 9187586568371679461560) (lf 828743704692031500) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537312389) (lf 7114227723) (lf 10537312389) (lf 10537312389)) (node (lf 1387172460461703188) (lf 105558888316992) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008928926708908190) (lf 1130511270018580522) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 7969786154746709934100) (lf 3293467) (lf 3293467))) (node (node (lf 8117414157133615939724) (lf 918820093004709916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 8265123241897275113548) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608643239) (lf 138004682899566) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490133) (lf 7305793443383040573466) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 85765396856843) (lf 8560181054193896308774) (lf 1597579)) (node (lf 319523) (lf 9150611975841031946284) (lf 319523) (lf 319523)) (node (lf 120410416439491) (lf 134703730999304) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317522370608) (lf 101166881308680) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1302673) (lf 1035930177937129530) (lf 118761215950936) (lf 1302673)) (node (lf 8707709976289488437388) (lf 864793388674187322) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734814781461) (lf 1130512368456482842) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 7010456379322219577356) (lf 1810621) (lf 1810621))) (node (node (lf 118757994446996) (lf 119856096428122) (lf 118757994446996) (lf 118757994446996)) (node (lf 1414164371814563866) (lf 8486511185782886891584) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123709890961617) (lf 1130534360165761072) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309867) (lf 8560262109091584475156) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 1026906484061798428) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 136347495612500) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 891789696731021320) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 122058140024864) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 1116978478555529244) (lf 855785096081817648) (lf 13221601413)) (node (lf 3288637449) (lf 1035933474257109044) (lf 3288637449) (lf 3288637449)) (node (lf 130305886871749) (lf 1130488178260787212) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 130854232637448) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 1035933476472012864) (lf 999907981678657598) (lf 3288473613)) (node (lf 11745452199) (lf 8265060181606887161914) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 1130514567882424352) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 828759097855049740) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 8043555121041219354652) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 126450682986568) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 1044939575007182910) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 936839992024809494) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516209168) (lf 8264979109117012951084) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 97926681079912863791333380) (lf 1035947767908483158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835916005) (lf 738672804676943880) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506539) (lf 7305703376888051138596) (lf 3506539) (lf 3506539)))) (node (node (node (lf 106507) (lf 1035922479140667403) (lf 8560172052492199690288) (lf 106507)) (node (lf 783720904639398026) (lf 1035940071326974004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1130488178797658132) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 1044943972181000200) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 112155958018059) (lf 999917877686108228) (lf 12013707411)) (node (lf 105564995961004) (lf 1026922976736215098) (lf 105564995961004) (lf 105564995961004)) (node (lf 120410684874907) (lf 1130500274633703462) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 972891878117277708) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305586188) (lf 8412553052910864777244) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105565935583406) (lf 1117018059967332424) (lf 105565935583406) (lf 105565935583406)) (node (lf 130307766132933) (lf 1103500669249847366) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 8560172038198548529174) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 1035922479140896812) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 9150612001129799385178) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315742797) (lf 792721498568917000) (lf 7315742797) (lf 7315742797)) (node (lf 3408249) (lf 936857585150640164) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 3506559) (lf 122058140074022) (lf 548899)) (node (lf 6778363941) (lf 94565114232876) (lf 6778363941) (lf 6778363941)) (node (lf 58829174317131) (lf 137999446966280) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040902862) (lf 792724797103849480) (lf 16040902862) (lf 16040902862))) (node (node (lf 6346382602072256233604) (lf 136347495333895) (lf 114362364133444) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 1117012562409111604) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 1130514567211335702) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25502318700) (lf 7453151215494289850380) (lf 25502318700) (lf 25502318700))) (node (node (lf 10256777031044682629126) (lf 123154362794070) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3422871575) (lf 105560230494272) (lf 3422871575) (lf 3422871575)) (node (lf 23623114840) (lf 138003608846378) (lf 23623114840) (lf 23623114840)) (node (lf 3473693) (lf 122058139926548) (lf 3473693) (lf 3473693))) (node (node (lf 2214846491) (lf 1008892084881113116) (lf 2214846491) (lf 2214846491)) (node (lf 7121298999747529801888) (lf 9150566957436944203852) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805324288199) (lf 130856782831726) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490135) (lf 6125057710773940551712) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 85766739034123) (lf 999917875672842278) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 102259413696564) (lf 127005338427555) (lf 127005338427555)) (node (lf 981896882577490058) (lf 134704670638088) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811091) (lf 909823886718533640) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 102261695397899) (lf 122060287705176) (lf 1433739)) (node (lf 4228259887) (lf 8412580091001303466042) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 138003608715290) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3129406) (lf 999883789067042828) (lf 3129406) (lf 3129406))) (node (node (lf 118759605141652) (lf 123154362876000) (lf 118759605141652) (lf 118759605141652)) (node (lf 103916399583387) (lf 1035933474525855808) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345375905) (lf 138002266783818) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522861) (lf 999883789738131478) (lf 3522861) (lf 3522861))) (node (node (lf 8191210140627843104918) (lf 94562832252972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 119853881704532) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 122055186022408) (lf 7047274569) (lf 7047274569)) (node (lf 3424613) (lf 936857584882204704) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 837764097751072812) (lf 972878686393663536) (lf 1105927)) (node (lf 1333122667527847972) (lf 5637734452) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 130306155323589) (lf 1130496974353940492) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 972881979022753800) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 112159246352456) (lf 999917877283455038) (lf 10805715085)) (node (lf 16040452263) (lf 1035930175722389562) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 1130494776941264932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 855785093665898508) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 864776894657495068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864795044787617948) (lf 123151745466440) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876069) (lf 1130512371275055172) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 936845489583030294) (lf 3522875) (lf 3522875))) (node (node (lf 12953329823) (lf 864785692092792876) (lf 12953329823) (lf 12953329823)) (node (lf 112163408068740) (lf 1035951066443415638) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030211084331) (lf 891795194289242120) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408241) (lf 855785095276511268) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1155211) (lf 102258474123275) (lf 8560181059691454447664) (lf 1155211)) (node (lf 1417261) (lf 119852807913524) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 1130507970007253012) (lf 14027448523) (lf 14027448523)) (node (lf 141303956300009) (lf 14899871752) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161207443) (lf 1035940071326973963) (lf 122059750948934) (lf 14161207443)) (node (lf 105564995944592) (lf 105558754000960) (lf 105564995944592) (lf 105564995944592)) (node (lf 9224362949183415074970) (lf 1130507971215212582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 936838892378947604) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186389) (lf 8265006121918684200988) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015844126878) (lf 981896874993287244) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074085041039229092) (lf 1130531063107223622) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195211) (lf 972891878788366358) (lf 3195211) (lf 3195211))) (node (node (lf 3422904355) (lf 8265060173910305767468) (lf 3422904355) (lf 3422904355)) (node (lf 126457663250566) (lf 1026943867457142880) (lf 126457663250566) (lf 126457663250566)) (node (lf 892973) (lf 909815090625380360) (lf 892973) (lf 892973)) (node (lf 3506553) (lf 122059750670372) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 9060122635) (lf 999903582021468198) (lf 1204357)) (node (lf 125905692565637) (lf 8486484153190006341676) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 138000118136840) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 891803990382395400) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980775231620) (lf 102259413696523) (lf 114362498351174) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 1117015860944044084) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1130493676758532122) (lf 5839167571) (lf 5839167571)) (node (lf 2056381) (lf 8559955859918876213260) (lf 2056381) (lf 2056381))) (node (node (lf 12416458903) (lf 7114244107) (lf 12416458903) (lf 12416458903)) (node (lf 170427658059798) (lf 105560230510656) (lf 170427658059798) (lf 170427658059798)) (node (lf 123710025212121) (lf 1130507971886301232) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211553) (lf 999906879348441108) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 8265123215508996046876) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 9150611993433217990732) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 675616911396012040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 7231871362397781671968) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 85767544340491) (lf 1071978768245833766) (lf 4630585349)) (node (lf 126455515504774) (lf 102261695397940) (lf 126455515504774) (lf 126455515504774)) (node (lf 1495254455082893324) (lf 16846143496) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2023669) (lf 1044931877552914440) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 105557948629003) (lf 130856783380590) (lf 1695879)) (node (lf 7449468971) (lf 102260219117626) (lf 7449468971) (lf 7449468971)) (node (lf 1540279456911474710) (lf 1130494776672829472) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 17248821441) (lf 828752500785184780) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738724379) (lf 125351439925259) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 1026932871938015304) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005126304) (lf 138004682702958) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473717) (lf 7305631311597431685142) (lf 3473717) (lf 3473717))) (node (node (lf 53328528777233) (lf 1008900880973856812) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 123152416637012) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 747678904554258440) (lf 8121032805) (lf 8121032805)) (node (lf 3359079) (lf 7305658340891777351716) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 94567060275244) (lf 7305766433879904206896) (lf 581639)) (node (lf 90067113590792198824411146) (lf 125351037042740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 1103490769752735756) (lf 121509793800333) (lf 121509793800333)) (node (lf 991349) (lf 909834881834975240) (lf 991349) (lf 991349))) (node (node (lf 14027071633) (lf 123154362794056) (lf 7969885260326791331908) (lf 14027071633)) (node (lf 4362477613) (lf 102261695627322) (lf 4362477613) (lf 4362477613)) (node (lf 50033349713947) (lf 1130507971080994852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 1071957875780075532) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 1026906483658752028) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 136347495612488) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280644) (lf 138003609059396) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 122058139942934) (lf 3440961) (lf 3440961))) (node (node (lf 106113677893777) (lf 8412580083304722071596) (lf 106113677893777) (lf 106113677893777)) (node (lf 125358017388676) (lf 125351439925334) (lf 125358017388676) (lf 125358017388676)) (node (lf 61030076604459) (lf 1044917583901540360) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539313) (lf 972878685588357156) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1155085) (lf 112155286732811) (lf 1071971072335527984) (lf 1155085)) (node (lf 26941055082509) (lf 7114227764) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 138002669142036) (lf 13893198023) (lf 13893198023)) (node (lf 136905775325369) (lf 1071975465952673800) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1220629) (lf 9060401236) (lf 8560262136579375169606) (lf 1220629)) (node (lf 3557187619) (lf 1026926274868215872) (lf 3557187619) (lf 3557187619)) (node (lf 15101305037) (lf 138002669289510) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 828753600833699860) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 918820090991411228) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 112157300260940) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 138003609108554) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 7305631313796454940698) (lf 3391821) (lf 3391821))) (node (node (lf 12013838499) (lf 9150503889449974857772) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1035953265735155812) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 747687700647411720) (lf 15906676941) (lf 15906676941)) (node (lf 3375485) (lf 828755801064947750) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 9060384779) (lf 7969876236634862157862) (lf 1204359)) (node (lf 125355399856260) (lf 8486511174787770613804) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 134703328296968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315726385) (lf 1044926379994693640) (lf 7315726385) (lf 7315726385))) (node (node (lf 647215) (lf 981886982408585274) (lf 1071965575314260038) (lf 647215)) (node (lf 8707709976289488486564) (lf 126450951569460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 138001058578458) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 7231799293808627335180) (lf 2105533) (lf 2105533))) (node (node (lf 14563942549) (lf 1026940568519524363) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 8486484164185122619456) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 138002669371440) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457321) (lf 972891878654148628) (lf 3457321) (lf 3457321))) (node (node (lf 12819112095) (lf 9150566931048665137180) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 123151745466452) (lf 5033730115) (lf 5033730115)) (node (lf 8781695141208057757862) (lf 747674506507681800) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375457) (lf 7305703374689027883040) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 1008892084880637963) (lf 1071957877793341482) (lf 4630683653)) (node (lf 7046750245) (lf 105558888153140) (lf 7046750245) (lf 7046750245)) (node (lf 121510062301387) (lf 1103463281961631756) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007219) (lf 13960151048) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 105558888153099) (lf 7969876249829001691198) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1026922976333332538) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 1130507970812559392) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 999890386136907788) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 136347495776267) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224218816401005428890) (lf 5772050504) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6913040483) (lf 114361960931390) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 936838892513165334) (lf 3408183) (lf 3408183))) (node (node (lf 10625756950164884652048) (lf 7084387488397454164012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 1117018059967332436) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032777) (lf 972858889278226440) (lf 8121032777) (lf 8121032777)) (node (lf 3359083) (lf 828755800930730020) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4899020805) (lf 981879282806915083) (lf 7305793455477668479024) (lf 4899020805)) (node (lf 102816082665643) (lf 112155823800372) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707800064226900869260) (lf 138002669076492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040053) (lf 1044942872669356040) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 7114129419) (lf 972891881875374148) (lf 1812111379)) (node (lf 401425) (lf 8412724206189379584058) (lf 401425) (lf 401425)) (node (lf 1558295504352788506) (lf 138002669273124) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 8560172032700990390284) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 837755297430192156) (lf 18143888187405) (lf 18143888187405)) (node (lf 516127) (lf 1035951066443415624) (lf 516127) (lf 516127)) (node (lf 107598678076773038304034852) (lf 1130514570432561222) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3547567) (lf 7453367393773962166294) (lf 3547567) (lf 3547567))) (node (node (lf 15101075617) (lf 94563771940908) (lf 15101075617) (lf 15101075617)) (node (lf 56630151028807) (lf 8486511200076538052698) (lf 56630151028807) (lf 56630151028807)) (node (lf 13355929156955920744490) (lf 909811792090447880) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3473779) (lf 936853187104063524) (lf 3473779) (lf 3473779)))) (node (node (node (lf 81000834017446539126980612) (lf 5771788299) (lf 882809992917844030) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 125351037157428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 1130491477466808342) (lf 16040714439) (lf 16040714439)) (node (lf 136904835801273) (lf 6051198665889813790732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182836931262867980292) (lf 125353386082388) (lf 127558248693864) (lf 10182836931262867980292)) (node (lf 12550824099) (lf 8265060184905422045248) (lf 12550824099) (lf 12550824099)) (node (lf 123710025195679) (lf 1130534359494672422) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162395) (lf 8560036929110215540756) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 1035913683047874588) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389089) (lf 1026932871938097228) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208364209916567371846) (lf 16846143696) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3375445) (lf 828753601236353050) (lf 3375445) (lf 3375445))) (node (node (lf 15235080355) (lf 1026915279752036396) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 137999716098084) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 855774093314916360) (lf 1957999) (lf 1957999)) (node (lf 3473789) (lf 7969786164642314584102) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 909828290939273254) (lf 548869)) (node (lf 3557072931) (lf 1008900880974135340) (lf 3557072931) (lf 3557072931)) (node (lf 12101532535098123517960) (lf 137998104625160) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 909359) (lf 972867685371379720) (lf 909359) (lf 909359))) (node (node (lf 112710479093893) (lf 126450682724363) (lf 1044939579503476798) (lf 112710479093893)) (node (lf 103915460059301) (lf 1026940568519524404) (lf 103915460059301) (lf 103915460059301)) (node (lf 123159329751244) (lf 1130507970141470742) (lf 123159329751244) (lf 123159329751244)) (node (lf 9445854496202495295672) (lf 7010429357724455305228) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85771907383428) (lf 136348502523988) (lf 85771907383428) (lf 85771907383428)) (node (lf 11363716796102272647188) (lf 981890277923520576) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123160269275294) (lf 1130512369530224682) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375389) (lf 8560081965106489327636) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 1026906483659014172) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288670369) (lf 8412697194487219961932) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726957799) (lf 1103509466550960216) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539285) (lf 7969885237237047148570) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 837755296490422283) (lf 972891879862108198) (lf 1335443)) (node (lf 385063) (lf 1035922479409578028) (lf 385063) (lf 385063)) (node (lf 8043708269824413548682) (lf 138002265882632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317388120112) (lf 855780690384781320) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 1433745) (lf 1035930175722176523) (lf 14899871928) (lf 1433745)) (node (lf 1433647) (lf 864793388808405050) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1130514567479771162) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445858999802391134396) (lf 7305604284502109274124) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 972878685320429716) (lf 1117012562409111563) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1414162721943142426) (lf 1008911876761583680) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709890896033) (lf 138001461477438) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375405) (lf 1044957169273602068) (lf 3375405) (lf 3375405))) (node (node (lf 12819095703) (lf 1035913683316555804) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 1008926169741606996) (lf 15235326147) (lf 15235326147)) (node (lf 7047274597) (lf 909804095508938760) (lf 7047274597) (lf 7047274597)) (node (lf 3539297) (lf 1044936279357980704) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 1116978477548142603) (lf 882806693846089776) (lf 11074183301)) (node (lf 7046832165) (lf 105560230330420) (lf 7046832165) (lf 7046832165)) (node (lf 112713566560397) (lf 1130491476795719692) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 882809985133166600) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 1035933474257109003) (lf 972891881472720958) (lf 2214731785)) (node (lf 12819226795) (lf 918836585679126586) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 138002669240352) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 7305703363693911605260) (lf 3449251) (lf 3449251))) (node (node (lf 120409073885339) (lf 8264916049926136627228) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 7114227784) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 1130531062570352702) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 7969741119849947774998) (lf 3440955) (lf 3440955))) (node (node (lf 10805829789) (lf 837764095804915756) (lf 10805829789) (lf 10805829789)) (node (lf 125907840311491) (lf 119853881704534) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638249700) (lf 747680004065902600) (lf 15638249700) (lf 15638249700)) (node (lf 3539307) (lf 936845490522554404) (lf 3539307) (lf 3539307)))) (node (node (node (lf 221195) (lf 94567060553772) (lf 936857585955946544) (lf 221195)) (node (lf 837765199746654346) (lf 112157300195380) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5302214727) (lf 1130494775867523092) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988130267224) (lf 114362765885448) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161191059) (lf 981896874993221643) (lf 8560262135479863541828) (lf 14161191059)) (node (lf 97318457409680) (lf 1035930175990972474) (lf 97318457409680) (lf 97318457409680)) (node (lf 9224371956933029675210) (lf 101166210785318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 936833394820726804) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 837755299711893532) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935583390) (lf 126450951569480) (lf 105565935583390) (lf 105565935583390)) (node (lf 130307766132901) (lf 1130522267014070342) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 936857584211116054) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 94565114118188) (lf 2886000675) (lf 2886000675)) (node (lf 113263053914246) (lf 1035947768177016922) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315742765) (lf 855771894291628040) (lf 7315742765) (lf 7315742765)) (node (lf 3424633) (lf 7969885242734605287460) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 1044936279760633894) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 1116987273641639980) (lf 6778429477) (lf 6778429477)) (node (lf 50032947060803) (lf 137999715434504) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902830) (lf 101166210138120) (lf 16040902830) (lf 16040902830))) (node (node (lf 7526974222789667537028) (lf 136347495333899) (lf 972885284000301124) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 1026943867054456884) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329751184) (lf 138003608682518) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105595) (lf 936830095748923404) (lf 2105595) (lf 2105595))) (node (node (lf 86871553228934) (lf 123151745466379) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228177943) (lf 1116998268757901376) (lf 4228177943) (lf 4228177943)) (node (lf 193520556769312) (lf 1130531061228175402) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490077) (lf 1044936278552674324) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 1026906483659030556) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 8412724216084984234060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805324288167) (lf 138004683014254) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359067) (lf 6493992592248802672672) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 918820094950866972) (lf 8560262118987189125158) (lf 872488965)) (node (lf 95668720124038) (lf 981886979388424244) (lf 95668720124038) (lf 95668720124038)) (node (lf 981897982089117834) (lf 138003205521416) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 114361020841992) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 102263910383674) (lf 1044953873154637912) (lf 1695883)) (node (lf 7449485359) (lf 8486367067296275890234) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486509076) (lf 1071941381562155034) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 25636487230) (lf 8781343810401557757964) (lf 25636487230) (lf 25636487230))) (node (node (lf 1269787) (lf 123152416636939) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 1116998268758081600) (lf 105015911276715) (lf 105015911276715)) (node (lf 9445746397716005191888) (lf 16846028984) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375413) (lf 6125039690877872898070) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 918828887084269612) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1117012562409111636) (lf 14161633475) (lf 14161633475)) (node (lf 860263) (lf 1044912086343319560) (lf 860263) (lf 860263)) (node (lf 3457381) (lf 122059750637600) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 837764092583575563) (lf 122058140155952) (lf 73735)) (node (lf 1333122667527831560) (lf 5771952180) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 114912724033677) (lf 1130500272888872972) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 122058541875208) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 9060384840) (lf 1044957172092174398) (lf 11879456909)) (node (lf 16040583343) (lf 102261695610938) (lf 16040583343) (lf 16040583343)) (node (lf 16711950553) (lf 1130496975964553252) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 891813890684928012) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539944263818) (lf 85767544537116) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 125351037157448) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 134704134651972) (lf 57731139264581) (lf 57731139264581)) (node (lf 3350935) (lf 7969786155846221561878) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 864785692227010604) (lf 10805813393) (lf 10805813393)) (node (lf 1026932878448541828) (lf 123152416637014) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 59930565173323) (lf 114359275798536) (lf 59930565173323) (lf 59930565173323)) (node (lf 3441009) (lf 882806693040783396) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1269899) (lf 105557411659787) (lf 972891880533196848) (lf 1269899)) (node (lf 26941055131685) (lf 123151745450036) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1130512368053829652) (lf 14027448519) (lf 14027448519)) (node (lf 141303956299993) (lf 127557308317704) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013756563) (lf 112157300195335) (lf 1044949476047650886) (lf 12013756563)) (node (lf 1466419) (lf 105558888218688) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 1103490771497566246) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 7969732111551181389844) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230805) (lf 8412580074508629049372) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 1008918473160163404) (lf 1581121) (lf 1581121)) (node (lf 9003056068993060733092) (lf 1130534361642156102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293515) (lf 122059750555670) (lf 3293515) (lf 3293515))) (node (node (lf 6644129827) (lf 8412634126500250615852) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177349128326) (lf 9150612004428334268512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693645) (lf 114359946969096) (lf 7315693645) (lf 7315693645)) (node (lf 3539321) (lf 1044949473765949476) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 102263641554955) (lf 8560145025396877279270) (lf 1335429)) (node (lf 94569074278532) (lf 981879283881033772) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 138000520839176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449976937) (lf 909818389160312840) (lf 7449976937) (lf 7449976937))) (node (node (lf 253969) (lf 918836583665713163) (lf 972886383511928902) (lf 253969)) (node (lf 103915460010125) (lf 1035953265466703924) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1130494776270176282) (lf 6107603027) (lf 6107603027)) (node (lf 2105589) (lf 8781316788803793485836) (lf 2105589) (lf 2105589))) (node (node (lf 14563942551) (lf 136348502523990) (lf 14563942551) (lf 14563942551)) (node (lf 16711688377) (lf 1116998268757917760) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212113) (lf 1130511270421233712) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 936857584076898324) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 8412697168098940895260) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 1035940071595622476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805189808295) (lf 693631310173929480) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 7305658338692754096160) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 85770967367708) (lf 8781695105466144456742) (lf 1409392645)) (node (lf 1035923583015338118) (lf 105557948629044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124496039062568972) (lf 134705744510984) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056437) (lf 104465953177608) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 918839882200645643) (lf 1071984267011932264) (lf 1433759)) (node (lf 4228243495) (lf 102260353335354) (lf 4228243495) (lf 4228243495)) (node (lf 12617969311018801217558) (lf 1130496975696117792) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141303889002688) (lf 6494001588452941152268) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85231410240267290920763402) (lf 1117018059967332363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029098) (lf 1035940071326974024) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9445746397715736690848) (lf 1130511271360757822) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3506485) (lf 936836693489877014) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293661) (lf 1026915279751774252) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734143692867) (lf 1117015860944044116) (lf 46734143692867) (lf 46734143692867)) (node (lf 7047258185) (lf 792714901499052040) (lf 7047258185) (lf 7047258185)) (node (lf 3408231) (lf 936839992964333604) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 94567060373548) (lf 7969849220534656024624) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 126450682888244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 1130512367516958732) (lf 130305886822541) (lf 130305886822541)) (node (lf 958565) (lf 114362363183112) (lf 958565) (lf 958565))) (node (node (lf 14027202705) (lf 123151745351691) (lf 999907982081310788) (lf 14027202705)) (node (lf 401453) (lf 8265123232001670463546) (lf 401453) (lf 401453)) (node (lf 190221619183690) (lf 1103490771363348516) (lf 190221619183690) (lf 190221619183690)) (node (lf 3326217) (lf 7305766414088694906892) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 1035913683047710748) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592303) (lf 1026940568519524424) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304280612) (lf 1103509465208782916) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 1044936278686892054) (lf 3473729) (lf 3473729))) (node (node (lf 123705863938193) (lf 8486367059599694495788) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 126450951569494) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535475786) (lf 720660604922314760) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3359091) (lf 122058140057636) (lf 3359091) (lf 3359091)))) (node (node (node (lf 42334217805837) (lf 9060384820) (lf 999917876343930928) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 136347495596084) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 138003608666132) (lf 14966972619) (lf 14966972619)) (node (lf 141303956185305) (lf 127558247841800) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801122323) (lf 5772050443) (lf 122060287901784) (lf 46732801122323)) (node (lf 483379) (lf 1035933474257174592) (lf 483379) (lf 483379)) (node (lf 15101304989) (lf 138003608813606) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 936839991890591764) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638221) (lf 85767678918684) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 1117004865827668044) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616135) (lf 1130534361910591562) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440973) (lf 936836693758312474) (lf 3440973) (lf 3440973))) (node (node (lf 15235063971) (lf 94563772039212) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 1117018059967381604) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676909) (lf 765702099425329160) (lf 15906676909) (lf 15906676909)) (node (lf 3391869) (lf 828759099599880230) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335431) (lf 9060401163) (lf 999906880556400678) (lf 1335431)) (node (lf 1026915284114751620) (lf 1008900881645305900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813212455107) (lf 138001863180296) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317522370664) (lf 792726996127137800) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 81605370723245044590002182) (lf 981886979388424203) (lf 114362766786634) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 136347495776308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 1130507970409906202) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 936831195260567564) (lf 2007229) (lf 2007229))) (node (node (lf 14564139157) (lf 1035947770123173978) (lf 14564139157) (lf 14564139157)) (node (lf 32439015923739) (lf 981890278997311552) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490641) (lf 138003608895536) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 122059750539284) (lf 3195179) (lf 3195179))) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 125351037157460) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 765688905285599240) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 8560081971703559094304) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 1035913685262712860) (lf 936856486041649194) (lf 4630814725)) (node (lf 3288653833) (lf 981890277923356724) (lf 3288653833) (lf 3288653833)) (node (lf 130306155323595) (lf 1130484879725854732) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056439) (lf 118759604551688) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 981890277923356683) (lf 999906882167013438) (lf 1187857)) (node (lf 11879702695) (lf 1035930175722291258) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 1103489671583268896) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 8560036924712169029644) (lf 3219847) (lf 3219847))) (node (node (lf 102815008792731) (lf 136348770959466) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227823600260169882) (lf 119852807913544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181475939) (lf 138002669486142) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 828753600967917590) (lf 3424567) (lf 3424567))) (node (node (lf 10625756967207516225564) (lf 837764093523214380) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55531042054213) (lf 126450951569492) (lf 55531042054213) (lf 55531042054213)) (node (lf 991337) (lf 122055722958856) (lf 991337) (lf 991337)) (node (lf 3391851) (lf 828759099465662500) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4899086345) (lf 1008900880973791243) (lf 936856486444302384) (lf 4899086345)) (node (lf 102815948431523) (lf 981896874993221684) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 138003608600588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 114362497417224) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 136348502523976) (lf 122059750932548) (lf 1812127763)) (node (lf 106114751783085) (lf 8486511182484352008250) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558295504352788506) (lf 138003608797220) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 7969885229540465754124) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305635348) (lf 837755298235498524) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405487) (lf 123152416637000) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108474425541) (lf 114362497802310) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178821) (lf 936856484699471894) (lf 3178821) (lf 3178821))) (node (node (lf 8265006124671624773776) (lf 981879282807144492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630687899719) (lf 1008926170412744794) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 114359544266760) (lf 1941613) (lf 1941613)) (node (lf 3506547) (lf 8560145024297365651492) (lf 3506547) (lf 3506547)))) (node (node (node (lf 81000834017453136196747268) (lf 119852807651339) (lf 891817192172601406) (lf 81000834017453136196747268)) (node (lf 11068532859376786243596) (lf 126450683002932) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 1130493676490096662) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812360920) (lf 6124985642184786214924) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182981046450943836164) (lf 126452897726548) (lf 130856783577198) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 8412634137495366893632) (lf 12550824083) (lf 12550824083)) (node (lf 123160269373646) (lf 1130500274902138922) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195163) (lf 999892585697067028) (lf 3195163) (lf 3195163))) (node (node (lf 6936696433977169445004) (lf 85769021095964) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197744825) (lf 1035940071327055948) (lf 141300197744825) (lf 141300197744825)) (node (lf 13208364209916567371814) (lf 134705745363048) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3391829) (lf 7305658335394219212826) (lf 3391829) (lf 3391829))) (node (node (lf 12013887651) (lf 1035922479140995116) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 138000521404464) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960551) (lf 882795691481792520) (lf 7449960551) (lf 7449960551)) (node (lf 3506557) (lf 8560081975002093977638) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286739) (lf 3441023) (lf 114361558679590) (lf 286739)) (node (lf 6778298403) (lf 1026915279752052780) (lf 6778298403) (lf 6778298403)) (node (lf 1663051) (lf 137998775795720) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 1044925280483049480) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552835717) (lf 9060565044) (lf 1071961177267748926) (lf 112711552835717)) (node (lf 95119232770189) (lf 1035947767908483124) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 1103489670912180246) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056411) (lf 7231790286609372577804) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 136347495596043) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 1008911876090396736) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610177917086) (lf 1130514568553513002) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391773) (lf 891813891221798932) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615890572) (lf 1035913683047972892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197695665) (lf 8486484170782192386124) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777095) (lf 134705745477736) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 8781559990880253329434) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 864776894657298443) (lf 122059750686758) (lf 1597587)) (node (lf 843815) (lf 1116987273641803820) (lf 843815) (lf 843815)) (node (lf 927853687049044106) (lf 16443375624) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958563) (lf 882802288551657480) (lf 958563) (lf 958563))) (node (node (lf 1695889) (lf 102261695397895) (lf 127557308973160) (lf 1695889)) (node (lf 3288719403) (lf 8043645209526441345082) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623812) (lf 114359545012250) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3129454) (lf 7453178237092054122508) (lf 3129454) (lf 3129454))) (node (node (lf 118759605059732) (lf 1026943867054456843) (lf 118759605059732) (lf 118759605059732)) (node (lf 105016045559979) (lf 9150593972437638709312) (lf 105016045559979) (lf 105016045559979)) (node (lf 141302345441489) (lf 134703329247300) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391789) (lf 7231817313704694988822) (lf 3391789) (lf 3391789))) (node (node (lf 14966579351) (lf 1116978477548781596) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 1026940568519524436) (lf 13624729795) (lf 13624729795)) (node (lf 7047274597) (lf 114358604627976) (lf 7047274597) (lf 7047274597)) (node (lf 3375461) (lf 7305766425083811184672) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 94567060111404) (lf 891813893100847152) (lf 13221666949)) (node (lf 7046733833) (lf 1116998268757737524) (lf 7046733833) (lf 7046733833)) (node (lf 130305886871693) (lf 1130493675819008012) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056403) (lf 891817184522125320) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 105560230330379) (lf 122059750883390) (lf 3288473609)) (node (lf 16040452267) (lf 1008908577555513402) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 138003608764448) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 999895883695128588) (lf 3482023) (lf 3482023))) (node (node (lf 120409073868947) (lf 8486276978811053899804) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559197) (lf 136347495596104) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 1130534361105285182) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 8560036930209727168534) (lf 3473723) (lf 3473723))) (node (node (lf 106113677910173) (lf 864785691287486508) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 1117012562409111638) (lf 125907840311429) (lf 125907840311429)) (node (lf 16644907238) (lf 792716001010696200) (lf 16644907238) (lf 16644907238)) (node (lf 3285391) (lf 7969786163542802956324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 352267) (lf 94565113888779) (lf 7969885249331675054128) (lf 352267)) (node (lf 837764100167843978) (lf 1117004865827602484) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 1130496974890811412) (lf 7449731147) (lf 7449731147)) (node (lf 206716307144808) (lf 972888576092618760) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10403111059) (lf 1008918473160097803) (lf 1044957172494827588) (lf 10403111059)) (node (lf 864788446912544912) (lf 1116994970223198266) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029675162) (lf 134702523793446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 936836693355659284) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638235) (lf 864776895194464284) (lf 103914654638235) (lf 103914654638235)) (node (lf 864796144299262110) (lf 1117019159478976584) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108474179749) (lf 138003609075782) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 999907978994302998) (lf 3457353) (lf 3457353))) (node (node (lf 3422871587) (lf 918828887621337132) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 1117012562409242714) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893029) (lf 882793492458504200) (lf 893029) (lf 893029)) (node (lf 3449251) (lf 8560181053094384680996) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 85770966892555) (lf 1071957877524906022) (lf 1106053)) (node (lf 55528894341157) (lf 8265123224305089069100) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 134701314785288) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040706222) (lf 855775192826560520) (lf 16040706222) (lf 16040706222))) (node (node (lf 7527046280383705464964) (lf 864793387331960843) (lf 122058945527876) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 1035951066443415604) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329734800) (lf 1130534358420930582) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056429) (lf 7969660049559096819724) (lf 2056429) (lf 2056429))) (node (node (lf 12416376981) (lf 126452897726550) (lf 12416376981) (lf 12416376981)) (node (lf 170428463464486) (lf 981890277923536960) (lf 170428463464486) (lf 170428463464486)) (node (lf 23623114784) (lf 1130534359763107882) (lf 23623114784) (lf 23623114784)) (node (lf 3522845) (lf 936856484565254164) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 1035913683047989276) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545760) (lf 1008918473831350348) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608413863) (lf 1071984262515638376) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 6494001599448057430048) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 918820090991050763) (lf 8781623047872106397734) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1008908577555300404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 14899126280) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 972874282441244680) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 1116994970222805003) (lf 1071975470918910040) (lf 1302663)) (node (lf 3154468903) (lf 864793390150582330) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1130534358689366042) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018081) (lf 7305631306099873546252) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437539397651) (lf 1117015861950873696) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276699) (lf 112155823800392) (lf 105015911276699) (lf 105015911276699)) (node (lf 8302034753247350751392) (lf 16846143672) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391797) (lf 6493974572352735019030) (lf 3391797) (lf 3391797))) (node (node (lf 53328528793629) (lf 94563637559340) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235375299) (lf 1026943867054456916) (lf 15235375299) (lf 15235375299)) (node (lf 8121032807) (lf 675621309442588680) (lf 8121032807) (lf 8121032807)) (node (lf 3506533) (lf 6494001601647080685604) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 864785695515344940) (lf 1044936280431722544) (lf 188423)) (node (lf 1400875) (lf 119852807815220) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 1130507969470382092) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 1044939574134423560) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 9060401224) (lf 8781695118660283990078) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 1008908577555529786) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16644833497) (lf 1130500274499485732) (lf 16644833497) (lf 16644833497)) (node (lf 3178761) (lf 114361558466572) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 85767678754844) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 126450683002952) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520133) (lf 1103500669115629636) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375425) (lf 999895884366217238) (lf 3375425) (lf 3375425))) (node (node (lf 12953329821) (lf 8043645201829859950636) (lf 12953329821) (lf 12953329821)) (node (lf 125357547602052) (lf 1117015860944044118) (lf 125357547602052) (lf 125357547602052)) (node (lf 61030076801099) (lf 972859988789870600) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457393) (lf 891813892295540772) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1400971) (lf 9060286516) (lf 122059750768688) (lf 1400971)) (node (lf 26941055131661) (lf 125351037141044) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 1130514567077117972) (lf 14966989007) (lf 14966989007)) (node (lf 136905775456473) (lf 122060286918664) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161240211) (lf 112157300195339) (lf 1071971073811923014) (lf 14161240211)) (node (lf 434227) (lf 981890277923422272) (lf 434227) (lf 434227)) (node (lf 14832853197) (lf 1130512369261789222) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 999889287162134548) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 8486367050803601473564) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356162593) (lf 1026932871938080844) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 114362766237770) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 1044949472826425366) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 8486421102795223040044) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1035951066711900256) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 972865486348091400) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 999917875538624548) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 105562176487435) (lf 7305793449980110340134) (lf 1597573)) (node (lf 125355869642914) (lf 9150566939844758159404) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 16845832200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976881) (lf 114360349671432) (lf 7449976881) (lf 7449976881))) (node (node (lf 385041) (lf 102260219002891) (lf 122059079745606) (lf 385041)) (node (lf 130303739076749) (lf 125351439925300) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 1130496975293464602) (lf 5704933443) (lf 5704933443)) (node (lf 2105581) (lf 6124994649384040972300) (lf 2105581) (lf 2105581))) (node (node (lf 14564139159) (lf 136347495612427) (lf 14564139159) (lf 14564139159)) (node (lf 16644571321) (lf 8265123235300205346880) (lf 16644571321) (lf 16644571321)) (node (lf 123710025179345) (lf 1130512369932877872) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 7969885233938512265236) (lf 3277089) (lf 3277089))) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 1117004865827848268) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 720652908340805640) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539291) (lf 8560036935707285307424) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 85767678558219) (lf 828759099868315690) (lf 2483134469)) (node (lf 3288653861) (lf 918839882200645684) (lf 3288653861) (lf 3288653861)) (node (lf 1495254455082844172) (lf 138004279394312) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2007267) (lf 107764488110088) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 105558753935371) (lf 7305793463174249873470) (lf 1695903)) (node (lf 7449468967) (lf 981886979388538938) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 1130500274231050272) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 126450951569419) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 112157300195400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746396616225063072) (lf 1130512370872401982) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3522869) (lf 999887088273063958) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293649) (lf 94565113954348) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042021443) (lf 1035953265466703956) (lf 55531042021443) (lf 55531042021443)) (node (lf 860261) (lf 101165002031112) (lf 860261) (lf 860261)) (node (lf 3424615) (lf 7969741127546529169444) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 94563637493771) (lf 999903582692556848) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 7114129460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132676) (lf 1130514566540247052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958549) (lf 972885277557686280) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 125353386082376) (lf 8560181070686570725444) (lf 1204243)) (node (lf 4362477613) (lf 8486484160886587736122) (lf 4362477613) (lf 4362477613)) (node (lf 190221619183642) (lf 1130512369127571492) (lf 190221619183642) (lf 190221619183642)) (node (lf 3178765) (lf 999903580276637708) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 85769020932124) (lf 18143888236557) (lf 18143888236557)) (node (lf 532543) (lf 119853881704520) (lf 532543) (lf 532543)) (node (lf 107598678058756990325784612) (lf 1130531062973005892) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506497) (lf 1071957876451164182) (lf 3506497) (lf 3506497))) (node (node (lf 123708011454621) (lf 864785693569187884) (lf 123708011454621) (lf 123708011454621)) (node (lf 47833655337027) (lf 136347495776342) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355938164705535475754) (lf 792718200033984520) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391859) (lf 1044936279626416164) (lf 3391859) (lf 3391859)))) (node (node (node (lf 80999653353768227677749252) (lf 5637570571) (lf 8560262124484747264048) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 119852807929908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 1130534358286712852) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185273) (lf 5534689831825006821388) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801187861) (lf 119852807913483) (lf 1044953874765250648) (lf 46732801187861)) (node (lf 417827) (lf 105560230395968) (lf 417827) (lf 417827)) (node (lf 14832738461) (lf 1130531060959739942) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 7969741118750436147220) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 981870486714122268) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421881) (lf 981896874993303628) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365639) (lf 138003206504536) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457357) (lf 999887088541499418) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 981879282807242796) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 1117019159479009382) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 792723697592205320) (lf 15906480301) (lf 15906480301)) (node (lf 3416479) (lf 7305703377987562766374) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 136348502523915) (lf 936857585284857894) (lf 1597575)) (node (lf 125355869642884) (lf 9150593961442522431532) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416455883) (lf 134703462531080) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657385143260479536) (lf 909820588183601160) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1187979) (lf 981886982677020730) (lf 122059348181066) (lf 1187979)) (node (lf 8707709976289488486540) (lf 864793387868880954) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 1130511268944838682) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 8559964867118130970636) (lf 1941725) (lf 1941725))) (node (node (lf 14564139169) (lf 1035947767908483083) (lf 14564139169) (lf 14564139169)) (node (lf 1414164371814629418) (lf 9150566950839874437184) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025113761) (lf 1130531061630828592) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 1044949472692207636) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 126450683002964) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 792710503452475400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 891813892027105312) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 972891880130543658) (lf 10000375941)) (node (lf 7046832167) (lf 1008911876090232884) (lf 7046832167) (lf 7046832167)) (node (lf 114912724082829) (lf 1130485979237498892) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 14899675144) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 1008911878707740736) (lf 936857586895470654) (lf 1140957193)) (node (lf 12819243183) (lf 102261695512634) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 1130511269347491872) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 828755799320117260) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 7084324429206577840156) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559227) (lf 123151745450056) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 1130522266477199422) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 7231871356900223533078) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919820304) (lf 837764094328520748) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 136347495776340) (lf 55531042086981) (lf 55531042086981)) (node (lf 860233) (lf 1044916484389896200) (lf 860233) (lf 860233)) (node (lf 3441003) (lf 7010555471708161441828) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 1026915279751708683) (lf 7969876242132420296752) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 1008918473160097844) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 1130534357749841932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130791) (lf 972886377069330440) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 112159246417996) (lf 1044949475913433156) (lf 10134659219)) (node (lf 106114751766673) (lf 1008908578226700346) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510733373595) (lf 1130534359360454692) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 8560181039900245147660) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635340) (lf 8043618171436002656284) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405471) (lf 1117015860944044104) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474425509) (lf 134704134668358) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 7969876227838769135638) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 1008900880974020652) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 9150593986731289870426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893035) (lf 738678302235164680) (lf 893035) (lf 893035)) (node (lf 3252619) (lf 936856485638996004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 95118293082253) (lf 123154362794036) (lf 114361961480254) (lf 95118293082253)) (node (lf 97318390292645) (lf 7114244148) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 1130494776001740822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445854497302812360888) (lf 6272559594774731063308) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981059645553156114) (lf 126450682986507) (lf 1044957173837004888) (lf 10182981059645553156114)) (node (lf 102266595197074) (lf 8486421113790339317824) (lf 102266595197074) (lf 102266595197074)) (node (lf 1008928926708908190) (lf 138001058709546) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 828759098391920660) (lf 3244315) (lf 3244315))) (node (node (lf 8117288054694580748428) (lf 8412634117704157593628) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 112157300277324) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208364209916567142438) (lf 138004280246376) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3424597) (lf 7453250302382673575962) (lf 3424597) (lf 3424597))) (node (node (lf 15235113123) (lf 94565114216492) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 138002266234954) (lf 57729259970569) (lf 57729259970569)) (node (lf 909419) (lf 891802890870751240) (lf 909419) (lf 909419)) (node (lf 3539325) (lf 855785095410728998) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p33579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f460451dd8d0e30948ba8c208d7334cc15686bd0d1249a493391dd0d7206948ec91df192a0d8c659836d0316043c6088c65009a05548fc46b98d7a4774933868718fe1ae40c68cb319ea44dc67951dd8d1201840328067192a33840d092348d731af463f804f1a6649a41568689013a1b8c35c871124d64774659526b8d121a1c1b1836d0382142427e8cf4a4d31a1c233846919e245d46775267818e3042932c6870a0e33d2931c8030e81488e06380c32446478c60252618d0e01c48ba842918aa10fc6b0525f8192031c605525d8cb2496e18091af0ccd49660c6819119211b663f886d8a24b18c434591250fa9495e32992558d9a1aaa929d1110f4d49466b092491af5479e31891e70f4d493e067924d8082022a925c7f10e39492623c9236a48f062c0ab809d00f2491637187ef0dad490e34485ff15c9478e23591e2a483119c2348d5aa47f1b9c04e523d813a0f7c373923b8fbe1d8a91cc05100a633ba8f1c06b0d0e478a916c6930d1a1a2491652378d0e141a91ad1b7058a48ce0128268a463482465b522f8d0e119c23492179a3245d468b51d980da476290ad1751acd1af669992170d7a48ba8f6c68903360daa35ed20523ca0b2402b86890d0e47b41b5822d015202dc0c481a90052077c0f7842d242a34740278d0b1ae61af4136826f188d485e1648057238a485a917c6930d1a1a2490c819b245b0e541b1522b8fbe1bda914c6f70fbe1b9a913c5d3191548960328067192d488e0638c28a443010410a417380d605cc8e951d7a3ae1b3a90bd217243f0b2490dc0570459485e164806b242634cc3438029243202dc0c481a9033610b468581df242e013c66e921b1a3948763e38700a437090c1368c250d7b0acc03384670ba6095438e86bd0dca02740648cc6a4330b248f5521785921a241b592158352069464652138d1207dc1344d5983c6019c226843f1ab235d401e839b00194846344837906c5483e15f91eaa41b0db41b1520b85920daa904c16523e9481e3f886fca40b1a4c3478689053e0a8c03782c52401480e151920183e209a28ffc4750a0d1d7e3f7875ea3fb1fc437251fb83361a2415f837f06cd47e60dc91f7813a475c38851f58d121a1c8f9c06d029947568ea815700d6317a8f8c6930d1a1a241b191ef86d60afc1ca51ed8d12066c1bd8366a3d71a241b551e9834246da8f3c8030fa94796344821f80de087a8f1c43f0851455e0389156a3c320143dec7f70f794766344868723b1087e1628264842f085c00a821ea3bf1a248eec37b06c5476e03691d89a67473c69951d981ce05428ebc7ef0dc547560a9815502ae31dc62f91d3807e022a8e8cd6d22ea35d28e7c689015e02c41b54d339a660b2415f8cfb1a4608f461c4d338d120d8c61c8d3306f2348c11e824319f647368e28cdea39702941b551c980ae471e16491c583de08b28e1c23d1a45470640487cf8c3e1b1e36387cea37f444c33251bd80b20e7c1f451bb802e00a410a51b98d521b3640086cd0fe71fcc34551b78d121a1c8dac06d02a146ce23c850686cb11e4296436386ca02d41b1473f899616ec8c046cb8d961cfa8d8c1f903f619428c5c34709ee462a364c6c90fd546be3f1872f8fee1cba362c7e50d8a1d4c1b851ad87ba12c28d5c0b90a09467e345850f233e1fd28d4c50d0cae124c3cf877f0951469e366874f06e546963a7873990061ce28d1c2d922654686285877d233f1fdc3ce47318e620dcc3628752a33b2004401872ca3370c0c8aec68b22ba1cc2877c60107ba43ba8ccc2ef044e0c3a3ecc7d90c61465e384877f8fce1dfa8cac77b0f1b200c3c6478790061e1a8c9c689066e0ce417d8262a3231c248c7c7e70e61463627b808103aa060a8c5c1d30102060a8c4c3470d49461e1628260a30b0b0c13151838d4e187440088030f914606332848f8a161f943f3879e890b1214053848ea2ff0d5c187517d8cae12ec24984a6a2f7004c01383caa2f307cc0f89170a2ef0cdc8b8806f03e20b14131452b874e14aa8bac07108e60e9c2165173a2e639a2342c6af0d0945ce73683f51cb90cee3448341067545c6344833aa2df028c05384fea2db0d14352516b80b20f9237cc7c70df145a62c0858b0ca1459e0d3810ca2cb02b4059802aa2c7179c8b0c6550ab6457e34587ab22bb1f9c3fc515b80b211cc1f2515980e230cc8abc475085945563588684a2a7197c3415151804e04128a7c4f308c1453605080af03b9452e2fb86a4a293196c34251478a3e4516237848ca2870ba48a0c0b503b944fe2e485c50cbe1a043468650a27b03441c282e88c230b04308452b80e211cc21245258a561494352513b8a3a1454352513988de12340518502a26b01c41d091348a0311b41f3c059073e0f9a27ec501016e13f289bc19d0a3e11bc2815135887211ac21251338d160dc43fa87f70ea144c62fb86470c7244be27b83490d4944b627b86a4a257103c2f1912989aa449e345878d224b200c3f951238bc6103c2ec51218ca6199c2aa87e30f531fdc3d4511f8d161ca43e887faa23b191c31c85f7223713cc352511989ba119c3535117881e136a88ac6670d52444e3f0911190062002887c2cb045944363298668a21717ac16b8624a2130bd41a7831e846b07dc1618234a20f126c26a510585ae17ac13b5103844e092a332c6530cc9) (ReplayFast.packedGroup 6 0x19495280c5031202d4054868902ae06e469f871706361f1c67086dd04ca09ac016807698cb01940c480b7016a4b6c8f88ce119960ac418d81e31a7e055463291d304d6094c307871d19f61fc493492d49a7f0374032930502691b4e0d6878f018a062405b80b5015e013434986910d1a0c3464e8d3f00ca037494f81530306477c0dc83910e2a1c5c96d87df0f8e340435f86d30dee1ba4157810b013a475c02f800d07b20e5c93651d7814602d401891d719a54a7e1868d3f020e1bcc94f52a5820e1a241b6836326020c348ef86f31a7e4a7e94f802d0062313c66991f125cd4a7e3c78c9d01ba019406280b7015e02a4026868700be1b3c3f786b7001a0e5c2168d39073a49b61f28d369a7f02d4054868903be079494f46f3835a041c3c781ab0d0e34f43798d3507fa34fc28b84fc8de71e3c64e80dd00ca06b408381ab018a062405b80a3009a4a9408586f30fde1b5c388930703761424243842f089a49b46275307814602a40aa815718d6313c01f92fd889a0232952c0b7015e1a1c27e85171a7e12bc9528d36a3bf1e3c3448363061a327406e81ad020e06ac0628189016e02bc026868702a6477c0dd87150fbe1b4c37b92fd021613f469e85171a7e12bc1fe8d37254a34d28efc1ad0f1e1a241b1810703561a1c8ef52fd8d261a440d6878f03061a241b18107018a013402f8031047a4bf497253058d0e1bf43f887132607477c0dd530186da1a241b1835719d54bfe68792cf19bd4bf605a924d19ba06a41868cd2a5db0ac41538d129b1302dc05a846508ce359c6c685938b26184a3c7c1a30f1e33d49798cdd25a2342c096814d016e02d405780a90d0e091c1168d8900524bb421692fb9b1a4be62e98d72a5ef0ae468752f5a5a23334979c0b5015e47128e6c0b5015e47326b5c59325da335c1238d6aa5e30fcc1ef52ef8ae608ba976c0b7016a162430952eb847a3472974ccc322ea33023c7c1a303421e3c1868d40a5cf08f4972cd13061a320a900d22b0dfd1e661ab8aae8e471e643914ccf8d12333c67e806f24014b3e0f892cea5c710b466c52e18172123296fc1f1053d1d963a68764a5bb0de417452db80d61a241408264a5b30b043075245a48a027296bc1f104294b56372809ca5a733f418d8d12a5a301bc33452cf8d1201bc13f8266a59b0c6c09a52cba46a1b6a964c31b04a54b1e24d84d6a58b015c45452c3857e0d9a958c0b525614b0603382528ccf194c33352bfa36e03840c352bd85a60dd295dc06d0d261a44343868900260114020814f02a2065c0c352b981a20e1490952b786a60dc2334c6890cd14ad640287438fee1d0a390c7c70e414ac605182e8a55f034417452a780b211b4952c39f07c91b7e39187990dbd4936066828d05c1484e15e82e8a3f303dc58551f180d60334146924c8cd307dc1618268829b19a41ac814ca3bf142427e46c38e4600343cc86c28f1f47643c751d7851a0b928e3c2bd045933463338c9b8d161f8c3fb87f48e371ccc3e8871a98c702748eb805e837f47dc0df4acd85824a323c7c1a3191919a634488ad0d0e2b640a68357253a0d3464d831514662b9c32c8acd092a318c33487e30fee1e3c26b4c9b8d261a1c346868919364abc1c74c638d1212f456946c98d921e0a454c2bd2389053695388a9254a32743438689115a041c63192b1029a334469f8acd238e2b7c0e88122a38f1a2425c8ad299a31a1c6928cd109fa3502668c68914661964266831715ce2afc2e091de98c7038495891b691534a9c3448a33115222b41b191c718c606841b582c9057e47e48f88ce91a2208dc66851f98d124a9c5198363115a22a48e38c6303420dac15f82cd05921964322863d255a089c57285990b46477e3448315256a2b9a631c6890d261a4464d8c6306f606044b2c96501ee2b328e3c6930d1e49e464d92111932471c6498209046e477c64a829b0592484a8e3d279242232648e391f919294ad6333920990021f828f8d1f11936066c8fd91e9241200940099205042947c68f881a119354ace2e18598a563068c6a052af832e073c0a652ad8d72338a955c80525531fdc3c752a78d5620143fb87432521469e16c83708e83469c3a047e58fce1f92375c6eb01394a9664e91d919091e2e3c587a310151df63fb877ca54719641788302a54310b469c529f84d2340294ec68925370d64557529985e20c0294bcd3908ce351a94ac06d0d12099c1328025016a46da949c197241147660cf91d8a5230bd41ac832082e7032c0b9528f859a4a36238860e9003200c40086aaa517194c17883210e82200c3f08666a513325c2e98ca4a50b0b4494286bd23be33a411e8c16a50b1a24166928506d54a1e23e860ea50b477c168819b24594a0e23880baa50306841b5527f8486332a93ec2cd0c1d49e607091e8a3bf0b448ef92790d71474e05180a923a549ee344831506c5477e8ef9279859a1a2493bc36b059a02dc307527588c6183a939c5ff1a65477e939818923be49d492c91b7004a004c10a926aa4b3496463c818b18f549d693991df03121a1c34491d906d602e48fc818b0a0e331a939cd330d120d8c1bd91e5047a088c92f8c130552014403385ff0c0647f612a809d23fa1c72938c0b701720daa937c6871a0e45d4682526d805a01e2935c237047a3032933c237196148d63ef86d2a3f3)) (q (ReplayFast.packedGroup 6 0x1c7464f83c30332067411682070eba04d4685800701b603741298c6104d622a40b98c7d04e230fa3aec6b925a20c6c986422da44a08b409d80dd191908b618d8d0a840f054c3c786b925a248949208189009a49b4977809d193e0f0c0ce8199040e1b943f8871d0dfa320c05781331a1608b445493130eba09ac681475d816e028c05486910d0e1a3c0458091002e010c2168456845b02bc05a81890d721e3c96892251906490493692ef009a027464f83c3033a342c98a82070dca1fc438e80b701521a44343868f1152318c3ae8c671a0609ac8e98c51045a1172681c78f0d724b44912825303c63372631c6b924da1e3c96892252482062402692ef013a327c1e1802d040e318c1fb811b1aed318e3c786b925a248949208189009a49b49778c62993f490493686b90f1e02dc05a80af01521a1c988842d25c60e8464f43c38f1e1ae4968922524820624026926d25de027437187ef0e22340c98d83c319694c6e681878f0d724b4491292410312013493692ef013a1b943f8871d0dfa320c05180b5063604d4003825304d60b9298cc42f0851340e1038d030a1233143c786b925a248949208189009a49b4977809d0dc61fbc38883570381340e34384fd1a054bde6408c3f18fa474c916c1e324594ba6026810a9a071e3c0a9834d0356331c0aa815718ea1d7406f810498cf028c054808d18b91d7635c92d124da4bbc920878f244a062405a80af008e00fc98a8c50845b0e8421642078f1e1ae4968922524820624026926d25de027437187ef0e224ba4988822d1a0e4c3465a92f5040e0f0e9798d0a840f0e7437287f10ed61aec37187ef0eba4904641878f0d724b4491280a3015201340a9815523e2319c666803f00624bdc0468d03085e0fcc20a83c30262081c006422da4da4ba4988878f0d724b44912924103120134977809d0dca1fc438e831b045a094c1359318845b1ae405a80af03be08b298ccc83262f028c05a82e4a62b013404e86e70fbe1d8c1f9839907be15cc1195313991a31d462e80dd02b204d2988c6b925a21e3c985c14d251232ba97ec5d308354bde05180a925f94bce3c786b925a2325c0c492f2a5eb1ae49688cb50f1e325c0c48c4b02ae342c979c1a7190234fc1a781b8a5df0ac497b52e9816e02a4343842d00524bd2971c6e70fbe1d8c1cb8029009a0fcc97783dea48349b41ea86b925a21e3c0c484691ada32bc6878d331b1a360c8f18d47033a069c62f831b1992323c0ab8d3e99234a946a0819b198d320e6488c831a2606a468e495b82ae256a64cc1ed03d617c4892441385620c6c004800b0276104c12c4c838f1e324464c86b925a233f418d81890d261a3c9208cb71a3a069c6418d3f02a605540ab8c69189a4bcc14d91d2a483067468e4c91816e02d430792410d721af4971930b0d724b4435e8d1f24821e3c9128189009a1a4c34686892622349404e93130dce324465a83910fbe0c6c55787630ba64ba2692c4671a494c4e0ce86b925e6090c66e53118d72090c8e6530b8d72490435e835725c54ba669280b701520134343860725d206746619175085a33041cb83a107be0fcc65f52e9816e02a402686871ae645d42168d67072e0e849744d258d0e4c2c692530f86124492986c19d1a154c2e234819d24294bc68ba8d72a5c74a946a052a18d724b44680878f244a02dc054804d0d0e00c40f1800d04aa0e5c2e992a0a4830b6435c80b7016a183c35e868d0d2606b41c882d525a21e3c347868924824b8c6578d0f25e20a6c0f792f58d724b9e05a80af04594b8e35c80b7016a02bc0548687048608b497a929d005207bc2e992e2a4831ae412192e69adb49046b684651ae94c266a081a719094c1e371809ca5e30dbc18d89baa5cf4bcc6694d1fa5da0aac68046b9816e02d430786b88da7347c2c38d168d731ae40d286d318f331e415b82b919d531e667d82b51a8d1b4e3698d8d18f21ae40d286d30f1e1a1c67a8d4119564b9c685831b25e24c062338469242b48546b952f1a5ce342c0f2878f195601940c480b701520134343809d0dca1b9c3f887df0e3a1d8c12c85d31ae645d42168d67072e0e842bc92e9a5e2354a973c0b501521a24134929f83e208e466e51ed8472333a649cc95047a326263fd2cf0472324a63cc6b903321b4c0628cc68d731ae464686d38d72069c63f82270d72069c63f823d190649b43c78c790352321411c8c7d259e320418d86d300ca0ad40ce8c7b018a062402691ed191e1a1c322863d0d120964572871d0b421fc48ba86e51916119c04e51ed834e1ae493685ff191d1b4e05a80a90d12077c0f2826919011ae6369830d0d713496343846708d24ba235cc6d30d7247b465d823d1a4a344c1c2929ea5bb174c68051ed816a1ae436991ed014602d411e8cb925ba32da952c19d035232ea94fc0a3016a0ba468947d78fee1f5c318522d84d6094a8ebc6870d120d6455346d38d7232cc0ce8cf48d731b4c8eb86b9242233a235cc6d323ae06b405b80b519c648b430786b8a3bf0e7c1e551d7a3ae06a497551d7835231969088d2e8da706b4083878f03564a94062804d0da6325467591d71892477c0a98c6519d61a4c3468391253a49b42ff8cfaa4db02dc05a860ea3bf475c624878f192a03140c480b501521a2469f831b19c209a496d81f124fe338a8ebc78f192a) (ReplayFast.packedGroup 6 0x34dc1f2c0dd063604ea1e1c1ab025e1e3c35c92d1244a062405b80b5009a1a1c34483e50352069c5ff926d078610248ba840b0b961bf43f886e5013a318494b831b15b234fc3048cc88b9704dc09c80dd06363212205c0b5016e1ae409781a917fe1e3c9689225031201342e586f701390f0e93683e5034e06a40d5812f0f1e1ae49689225031202dc02686870d12054c1e186ed0de645d4630929701ba0c6c56c813b0c121bfc66481730fbe055c20586bf18be360c5608d5923991bce6608d6d02ae4982376c153078649b405a80b70d7204bc1f281a917fe069c0d58c830f1e4b44912818901460134343809d0dc61b943f787f10d9e1bf438e876b0dda1c7c8ba88a901ba04ec18d8cbb1a721bcc97e8005800a017a454cc851916104c97e471f9a6e0c6c62843c3a4da02d405b86b9025e0f940d48bff25a2172c1e143e58d724b441f2926d016a02dc0978bff1a660acc641921119fd0f9693686b9190604bc3ae81ab0f1e4b449128189009a027438f92111a663004454868722ea1e3c35c92d1244a0624026809d0dca1fc43b581ab07ca4bf469543e5816e02bc1f24c01825e34a2454c6b925a233fa38fc6e50fe21dac38e86fd244a0624343871f027204dc0048d0b063634dc6a3917525fa34e238fc189014602a434381531a161bb438f8d37197645d40aa81571a7231ac62785d3007e1064217808c8e3f1a1c344831b18a222a456c46ed9992351c8ea831b04d604ec003825288231bb404e41ab825e1e3c35c92d1244a062405b80b5009a1a1c0d5819b033a35045ff8d0b0eba027437287f10dfa1c743b5926d1ace45d46c68d73040f0c6c2e984d30826095c12c8417180232620d5c12f0d72062405b80b50d0e06ac0d481a7040e2ffc38f8c3f081245d42c992970636318469f841098c3323c2338c8a8813069c0d4812f0f1e1ae49689225031233049828408987f4b4468285930b952ffe5ff82b1056634dc2c98d4697ff4b446808d050b264bba38fc2070356069c0d4812f0f1e1ae49689225031202dc05a804d0d0e027437287f10dfa1c7420491750b261bdc38f8135000e037412c9227191d1c7e0d582070dee1b8c3f7871103520624343831b260632ea37bc6e30fde1c440d486b925a234049798cb4881332246828d3701ba4b32103c20724da1024208cd251991102635c92d1025e172c04d81310266054c641878f244a02dc05180af009a05540ab840908ce49846378c571ab647c48e98cd904d600c40f182530e3e1f7c35f800d07cb0e5c1f2440982ae026c09881330d1205cc8ea8c5f08221024135828d1b062b1412b8cdf1ab21c7c3ef86be8b9749bc2338d0e840f06ac0d486b925a2081c2e585d1a5de32422e5c1ab0352081c0998153025e320c3c786b925a248940c480a301520134343809d0dc61b9437387ef0fe21f7c36787110dfa1c743b586f7078631448ba85cb19924a9466184130ba6105c12b842f00ea09ac0488c448b9704c40998153034e06a4641878f0d724b4491281890d0e05540ab8c3f25d2126c27e85090382318463185cb0ba2174c69c8bff261d318e3c786b925a24894026825906ae000c379805e98c30d5c6a34c3f98c230fc8f892f698a3054c660815502ae31b462a91f123a648b466b43c38f1e1ae496892250312013404e86e30fde1c440978c83016a02bc6808d0525ea47c466682470466163c686420782a604bc64186b9016e02d430985931982055c62a91f11ad506ae097878f0d724b449128189009a1a24685875d078606ac6288d330566027437187ef0e22081c6318cc6840f1e3c35c92d1244a04bc3ae8189009a342c1e181ab18a234cc159809d0dca1fc438e868702a604cc1038d6698a3320c35c878f0356484409780b7016a164c69443c38d7204bc3ae92d11a161e3c9128189009a1a1c0d28d4106360ac404e83c30dca1fc437e871d24da04d400382591ace3634454d17525f11d763438d671b124bc21e1c1530d724b440978d0b034a3504158831b0f1e48940c4804d0d0e027437287f10e3a49b46b38d8d040f331c8ba815502ae35cc63a8c5d0ba6474c135825682e71a1c8e8412f8f1e1ae49689225031201349369241025e32bc64b8c9f05660272097c17324da1ae496886870d120f0c097820715b21d740d48d011a8e22a42e98d388ebb1a1c1e1812f0d12081c56c8c5124da1e3c93981aa840f0f0c0978c5102e60624103875d03524a9469f8c848ebb0f0c628924124da1e3c35c92d1244a06240268c670eba0272633c2070786319a103c3c30262081a1e1c173078504be0978c5102e64904936878f0d724b449128189009a31f404e875d0352324668082b31a8d1d7635c92d10f1e06ac3ae8d3298fb05cc0c486870dc61fbc3888c6726064a92633c6e30fde1c446288c830f1e062434481ab242232e4631d20d037131460b98107034a4c22454c78f0d724b449129241031201340b9926d1a8e3404159809d016e02d405780a90d0e10b497183a11a6904be0b9812f040e0f0e0d68c90840f081c0d483c28ebb0acc68543c3840e3194641420782a605cc920926d19061e3c35c92d1244a06240268d011a8e32ec159815502ae02746358c4f0dca47c48e987f119a609ac35d871d254105ce920926d19061e3c35c92d1244a0624057804d25de027437287f10dfa))) (q (q (ReplayFast.packedGroup 6 0x1a1c89b91fb1a7932d63438cb180e210b2622d1cf017500c601881c708fa11bc69e8c451a361af464fc23d19e5311604b80b90d1200c40e3846f1a7a0d9c1bc8d2c835718049214031838e025c3438031018a06ac928913717f7492466049bd88de11e46b041ab838e00c406280bf188a01ac0638c91190a0c6c05e80970d0e191431e868907aa2fec2818c9925b226f40d585a123c610a46628cf3088a146c2bc8bf91579326602b82bd01752fee0e3847517f531163438c5b226e31124dec3d50d0e191431e868925b216844de91371986332465985d315c926f66b88d830ba626f2648c687196e44dc68d4c858d0e313489b8cb518ca3112626cc5b18ca3422621cd0f18ca317a5fdc031017e031c04c81c7009a11bc55f8d711a36316c1ce8c651a12078c3f8876100ba18041ef41e38dfa1c743b581e2937b0f54322863d0d123214679495b80e21a1c23a842d0742025c281831b049e0d34349868d0d1e1a2496c878f23c644dc28b829f0722256c5fc89bd05ae2a7a5fcc3f707e635424adc6930d2204b40c186891a2a313465b83f312b500c634381c7012e47fc01848a980e21a1c21683a1003e10a434782bd18ea02ec066914e8063071c04b86870062118c28346d386de2aba12bc3d508ca35b46b888a9251907b611e82410da500c60e380970d0e141c01882b100ca064c026809d0dca1fc437e871d0ed6310c0f181c708de35c20f5c0a701720b920f1c31b0562064c032868909a6104c2e9841704b222b412b842f0be2001c0f181ed03d609ac09a815300ea44945fc8bfb0082024a62ac47d188f0b2c3074c43838e025c3438507157f11bc23e8d828063071c0188687012e47fa018c1c7012e172c62181c700620ae69688c908263025c91b4031957e0ae40c981c7192200c4098475d812e1a1c8d98cee8263025c343813119c6077c206c0b90a0d077e037868904d207c493f4131812e1a1c283846f0eb900c60378065009a02740e380970d120aec9678c6504ca09a413581df026249246ad86e50fe21aec37187ef0dae01940268cd718aa00c4206413180ca013404e86e50fe21aec37187ef0dae311c018823919e231241ce8130988f1b943f886bb0dc61fbc36b8065009a3364623839d005a04c609880769923025c3438d0918c311bc2834abf838e172c55f4c43a49235b255fcd0f00de19a467d86e723851d8e23785170a051b9e687806f0cd233ec11c92fe856b0aac15a8ce28b971a1c04b820788fa141a0e3cc61040e172c6218005838e01940c98004838f02fc0e340059b1a0acc34391751ace11a4038804d013a1b8c3f786d7000a34746bd91e308d6320c62e40058d0e45d455f8d8d1ace11a4159804d013a1b8c3f786cf0dce1f7c3b18005012e0af4644cc751af500166c68d6708d2013467a8579000a0f7a2e5c2071a1601c43348cf50b964baa55fc68722ea359c1f98d53226a35ea2e5c0710576172a103cc611b1a35cc10380c5018e02fc6638d1d18ba47ec6a08c651a16174c18d868900ba2afa642c5a115cb15e45724c6585764b6a103cc611ae6081c621cd41188633d463286bc98874bac04b8689057e310c1b3420798c236342338065009a064c15c809d0dca1fc437e871d0ed6321496882071a1532166308d8d08ce01940c9804d0572027437287f10e3a33d46428d0b0ba60c6c0f28258990b33d46308d8d08ce01940c9804d05720274975806f0dca1fc435d86e30fde1b5c032804d0d120aec96d826504d2317413581df005a10366338077081a04c6098800c990709bc98c8c6698fb4ab46744c7580e21a1c23580d50d871b0c2164c6f847a344a636cd331a8d31ae8e18cfa8467015c1194c67805a01ea376c0c5018e1bb46614c63814e0ba2630cc61251a35ea630c2c105963474628c23d19e9310e1bc8d2e987f025c8f545cb8d1219a42e54c01818e02fc6264bff99fa2b0611e8ce091530b2c160871e8f1f33cc3aec23d1a351c7e68c86f7847a33c2376d1fb1a31102e344806f04d20074349868f0d1201bc1328269017607c420546c3803e02ea35cc26d2509172e134929f19e9164e23b860e8817033c15144098d1201bc163826900521a1c23b842c878711c4097c2c70c1d025e05a80b70f1e04bc05f8097188632a48f1860f2621072e9688d0a812f04bc05f80b7012e49841e1819d1ae60f0c0ce80b5016e1ae43078d8d25a2342c0cd8d4106361a242e981cb0f310f96294848c812f0f0c0ce812f017e031c0e38d73012e34720e3cc5d23c635ea0d5cc5f23c6360a04bc6b925a204bc05f83c3033a342c0cd8d410636066464680dd24da025c3c79225016a0e746c68c5d0ba606ac66e91f1038e49321e1c12f018e031465b83c3242232e21e1c12f018a02fc6228cc523c6330c35c92d1196a49b466485d30d0e1a2465d83c306360e6c56c8cbf081a113456243c3825e031405f8c45198a478c66186b925a232d49368cc90ba6031c65b80970f1e489465d831b198e069c63d80dd035632c40f7828d244106ae026803103c61b0c12c412f8d721e3c05b80b50d0e04bc0d58ca322ea164c98841ab825e1e3c35c92d1244a062405b80b5009a06ac1e18199033606745ff875d013a1b943f886fd0e3a1dac20485930d0e10248ba8d0b07ca22a406e813b063635021f2cc8f07ca351a204cc891a0a) (ReplayFast.packedGroup 6 0x1af4005823d24d10246004800508c649f2004c00502e600c434986870d1a1a2400481310016024409b831b15b218246c69137072233241b78aa6826f00140988687252e31b46a0917508d21bca098c00502620b2c93a4131800a118c04b86870262141c6a04131827204dc098800902e600c404b86930d0e1a34344831b027644dc1c88aa706de2fea09dcc51026104e609b8131001200142318031025a025c34986910d0e119409c8d411a72140c65d913723c644d428b8183189e2fe40ab897682730014232817300620c6c09c895b04ad04e612786930d0e1a3c3448d7323c60a7c62e826f138104de00480971a7a49440028463188e11946b8895b1af504c60028463188e05cc6898009012e04c46948d16826300140b984651a32256c68e4009800a05cc04b8009001604c42348467198a1a1c90a41319a1e01bc33482b8812300143438d831af611a423386f322ea35c2005d22f1a45002600280090b96342a004c463025d00160b9831d000a002435e8c7c801300141668c3e800b0c740b9803100ca025c0268687124604c49688d1f013a1b943f886fd0e3a1dac1e1822d000a04e469e8c6d1a6e45d469c86e70ba64bf420c8009001610bc09b825502a609ac1378c4f019e024209cc9bd1a3e248c03286870d120c6c56c889f027604e4560800701b6054c129826b04de09b493081df0ba634549248d5a800b08b41e1892300ca013418e817302624b4468f809d0dca1fc43b586e30fde1b5c0188687000a34f46368d051a7201c48f1846b1906313a002c22d0786248c032804d063a05cc09892d11a3e027437287f10ed600c404b868706362b040028d2483bf31dc62f8cdf008a077a002c46f00092b06344868715b217fc6c1422d82624b441168cfe8ebb015c2c783ea845b04c49688d091a02248c032804d063a05cc68f809d0dca1fc437e8031025a1a4c343868d06ae475c1c89137022608b21e1c92300ca013418e817302624b4468f809d0dca1fc438e86fd05960f0c3ae8d3d08e2184c2c482491a891d76165803100ca1a1c344831b113e04ec09c800701b6054c129826b04de09b49468c7318b6336c6238045014e022a1e1c2cb25a2342423886130b120924686413182622b043ae8cf482630f0c18e83d5026232fc31e86450b4205cc01886870d122b6456b860718d5077e067808a82630c745608ce103be04c467a41df8172077a560c23d06390f0e1e189238326062c65d8ccc87870f0c491817325da0c740188065009a1a1c344809d0dca1fc437e871d047a33ac18d889f027604e4003815304a609ac137826d1892493c66543c3863a248c1e18ac097fb10bc2444923993e0c760b98031012e1a1c3448d1b17fa248c6958d230d7a338c6678d171a5a11b42058cfd0ba62b6418e82410472344493d8a8924b62f9a205c2c50815333e35e8ce31a461a4c34386450c7a1a3c34483d50af216845f28ad70472333c12785d304a2346450991e3053d333e67e82c5199d248e0b989231a5705cc68d84711a5534b6343921698fb08f463e4d29a4923472491c031124634a4695c1311a3934a60b9806f0cd2338c12780b923d9334e0f6860a997f0c6c11e8cea92471a1c34492d319a6348a15cc23d19f505ce01880970d0e05cc02b92d1057a0ae42318cbf0c1e34a463684671152035405d8609124534a601880971a2a331692486f2997f118c15e83d508ca22a463a92d91ad922a63438d7b1ae222a428142b982e60af404b82b9032633148fd8cbf19990ae60b982bd012e1a241b582b902e60af496880570062025c4de860f1a5634f463680d518ea34b405d49bd937a34a468a8d3d08da34da694c47108f6358215cc173057a025c344836b02e60af4968803100ca025c02682b90c1e174404e86e50fe21dac6948d2e857305cc9688065009a340c2e8809d057234f42378d4085731b943f8876b1a0605cc968803100ca0ae4002846f08ea2afc6828d709a0711f46814d2f9a0234f46368c751a0a34e2696c6e71a7134ae9688031012e1a1c2838d158d0e1a246b38d0b1b1a45d468a4d298dca1fc43b5817325a2025c3438d258a0e001601880651b1a342c0028d731a0b0e7497e4cd38bfe2b6215cd2d10572342a666c1931a8132e604b82bf0d120d9c1bc91fb197105ce0b98c61812e483a0b9c1731a7a025c3438c611a811b9e343806f25ba248a0b9c0970d0e05cc23185070dcd1bce3438463012e140c018812d0d261a446b68d6123c644d489b85170306352c3798d6507fa25da373c6870dce4c046c646e788c64b620b9c173026200c434386450c7a11bc23c847d157e26f46698cf282e733d468292d918f200c43438689199a0f548ba81730dce345618d92f915b11b9e02c8097082735ec68580d519ad05ce0c98065009a027437287f10ed61c7437e80310d0e1a246c186e702e6035418d81e50826105444f813904a610bc03a815304d6024462f4ccd80621a1c322863d0b42359c6668d8c9a0b340c6828d6708da35ea682c6450c7a0f542d08cf500621a1c3448d8d0af20d6456b4d0388e235ea66ec76119b31fc43b54cd780de0aec05d442980e210a2632cce118ca3122669c5a1199b15e4663c5ff17c9071e04e9229021500c60e38687012e00c42834cbb8d0e34f489b8cba998b1a240c5836b197533060668c98997f)) (q (ReplayFast.packedGroup 6 0x31542ff8d7483c71a3434981ab0722035c9688005182a024462a85ca8357001460c8005184a099404880d725a248940c992d10ba20af402b80050d0e1a2461c8c131816119c2e9831b115a2b6445381e30fe21b943b0809d017a04ec060831d180a069c60382b5184200149688c130636174c15e81ab0b1e30dc34486350c8a1a3c17285b7051a15ac57142b588ce0e7434488a7000a1a1c30083e1095e44e428b8c2c84cb024406b82bd250d035e20580d7078508b6163861281af035c103c687037f024489b813a82e7134c8924151800a309206bc20702a21a4c346839101ae34646ba8cc306de0ad206bc1bf016a02a4346869302a20e4410386890122069c06b82650da60a1c0b98cb324ce32da0b9c17306de08b415ac5ff253908b63718cfa82e74b9467140d78d1a1a4c1c880d702e632cc1868c7a82e70dbc94e8173045a174c1868ce0837f1a3434981510722081c15a81930d0e10346788d191aea330c028836f0cd235cc3738d191986032403286930d221a1c62b81830da6055c05c89710a06182428481be8cd33464661836f1aea1a3434983910d12341c18d85ff155d10360a886690832024420686870dda141c2378cf28ddb1a1c373c50700de1a2405c846f04ca0a1c11b8cda8dc708dc66f440d8d0e1034369c06f0d261a3c344920304c919a6346869302a20e4410380d70b9700143448c391826302c2e9831b0da5035e34480d725a61e62103d26d040d10b62d591828833001460a44138a0e0242103c687040e0242205c005181105460028c1902a2077a1e1c0051831072e00281ca86d7001461c415182a2069c04841518d12054403782bb04d2007409d8091063b035423780ba84af009400e810c84a7491403d41ed86ae25620efc0051822072e1868c0682a304c409c930b000a191431e8689182230646128c390636174c61992490b422b94610413b800a30a2098c0051825025e16082e88123001461940098f8e1bc2002c009000a025c90c4005800a01c404b86870d1204c40a88027085a02e409d40058012025c344920b000a0534048800902760b1416680d71a662ffc2e986f682771a2404b836b001104c609d809198c20022005c2bf06d5002600280970d0e1a240048c9d00da05440138131000a002464e86870d1201b404b8151003600940a6800b19d64b4468085d3221e31b2005c00b18de0026004868700e2025c3448091000a025c34381cb0a0e32aa0e5c00508d632a2048c151004e10b423584751af50026004809125a2072c343809704a6141a0e5c00503be05320b9c1cb191d035e68c8cfd0ba6348a048c00b001204ec343868900da025c0a8802523b202442838009001604ec03691d90d0e1a2404b8151004a0244932800b25d5024634480b902e500260488c470016024400480d700da025c343868902a2006c01381ed19c633bc1f68587049233da0f6c00b0122002406b806d012e1a1c34481510036009c11e800b1a2e07b41f640d7800a334c64a40098122311c04882570012002c18e860f058e035c38f4009800a025c343850700110c7604b80c5018e48c460040d7873a119403482b5012e013404e86e50fe21aec5ff92650d0e1a24036809702a2038406b804d03ca0034017823d18d1095e0488c47001604ee0028c928123002c34480b9015a1a1c04b809102a2009423880b3027608bc2c4825685734bb468f8cfc84af35fc1248d1a8277002c238878e812300142388ca8801700140a680970d0e1a2409c8091193a31b40368151004e002c2e981319a7210b423a8d408017024400582bb1a01024609880970d0e141c0988005012e1a1c0488071085a009c8db8caa812304e40988005029a025c09d80910576077e97d8d0a81231a4c34886870d120242098c1df017202cc09c92d1026200140a68097195232bc63a928883bf077c129c0b9015a00140a680970d0e1a242378abf08ea32a46b881510ba600941348d0883bf02e404b8c89027202e405680970d0e1a240ef91d902a200940b9c26902e5077e002814d195e325463f928882e700140a681df04a6174c0b94253991e08b61868cfa83bf33841868c8082631a1c34480ad012e04c20e5c5d3190105ce678830d191504ee0028caa82730b04681860e812301b48fa81510036038404880ba8263054401291c681230334068818680631d7c367400b800a025c3438689193a3404036923302a100260ca8c8d23b232aa002c0970d0e00c400280bd018e00240058c011a3601ac8f186ed012234cc6678d1708da102c67e85d30271024616684711889002e0048005018a32e2004c1310016002463680970062001406380bf0122313c8f18d390ba61a1c09cc05d16ad04c6005831b026104de3e9875b0eb20dd2098c031000a1a1c344805d156d002e00280c7018a002c00280bf018a32140e58005017e31940628c850012310c04b8031026204dc6b38059082504de34386450c7a0f542bc85a1123a104a098c0970062001406380bf00120244322863d08da16846b385790d0e331a048c6870c8a18f43448d1b1a7a360c626831b15b235ec2e986071ae22b5c8ba847511521682004c00908e24b6400280c7018a002e6488d1c8013001405f80c7017a00c404b86870d12346c69e8c5b189a0b0418d806b1136340c05d400582e6001400480911a66) (q (ReplayFast.packedGroup 6 0x15ac2b4804907460f2a488d10d11fe12f44884cfd8e8a463c95145d98bfe176267dc1d7071d33de1a6833699eb13c46774cf38f761dc2678c79d0a1533be0a284e699c715140154ce18f061fac8864cdf892a336e3c88cd38efe12a2667c2c506cd332e3f1910c999313bc32e86e4998f0b643124cc58bd210ca661c5450a8600aa65fc4c7095203cc0c38cbb835a144265cc06300ce0b5413c4cb786821a920eac1d5039202ea659c06300ce0d1c1a488c510c632ae16b8278995303dc0b04c9f897a31f264ec5df126d324e3e087da9923058444280f711fd323e3f982f124c60c92646cc9b0cc9322e63988fe99131a2c32b88fe990b0bc41924c8383e2098a640c06900c610ca63fc06900ce31d263ecc9b2219057e0328063036a057a63bcc770f2131ee0d6838e98ef1f948864c758a7a176a639c49509b531be1628331250131ae3bb870a98d301a4233876898cf004c10a4c6589ee462c1a380bb00d6060a630c4ef09d51f4e2be87b90fa530260dc8c0900ed317e2148cb10742453a62ec0450435316e0ad807698ab197410d4c51818610c401c807a989f13d40c3403180660fcc1ef803100bd3136624906707fa416a624c3f307ee417a29ac5f708bd14be29a86990a5d311e15f82e4988b02e42444c4381460b9261fc4d109fd30e6237850487530eac1d48650986f0afc1bc8c2498670e941e54c2d88da0fb2614c49509a9309606a82e892b701144ad87dc98430e043524c1da34a0dc260cc2c105c9305e06a8488982b0afc1744c1386be02ea608c2bf03520c72606c0df0219302e0dd807918131b643894c07874a0f3a602c47907d5300637786da97ff0e7c5fdc47922d522a691a86ef245622a402f4bf985e20c7a572c02904352b5e236916a923b0c04397875106e11be62b3891c801b1be40064297852e0a543524ac1873e45aa55fc51709192ade8bc8214955f06a427f4009801200321f0c13507c2096214ec6c10e590a6614e86a1053127062f387a2937b05d404549778a12133a4adc02502092566067844d011d24761cf83ce915b1c8c12a48a981fa12ec08548a78d161d641b943a5874a0e8c328489f859a0da244dc6cd0d4d200e3fa87ff8f42142a3fec67b0b8d1fee00b915084a7018c12947f98182491a3fbc06725911fc62d191728fdf1a248bb47e781a2450a3efc06318cd1f7602282148fb301548b347d18d0e456202fc04d00bd155e32a85568ab319542ac413580ca04d203dc06300f501f6031807c84ab019c12a43df80a60f7a03bc06300ed105e03484168217013c085441580d2105203cc06300f10c1632c83048607196418143078cb20c1a256c657095912ae32b84aa8953195c25443018cb20c0212cc06704b1106e034841a894f195c253455b8caa156a2a9c6550aa5155632a85548f8f1f9c3ec47b78fce1eda3c4c7e70f111cf63f3873c8e331f9c38c47ab8fce1eaa3d1c7f70fb91dce3fb87728e4f1fdc39347078fee1c1a35fc7df0d7d1bbe3ef86ee8ed31fbc98346b78fde1ada3adc7ef0ed11d663ad87588e971d6c3a547378eb61cda395c75b0e551c3e3ad870e8f431e8c3d047958f461e523c1c7a30f051de63d187788e1b1e8c38647c18fa21f023dcc7d10f711dde3e887768ecf1f443b347ad8fa21eb2360c8030d811eee40187ba8f67200c3d947178f8e1c5a35dc7f10d751a2e3ff868a8feb1ff434547dd8fea1a2a3edc7fb0d151f563fc868a8c631f7431847d38fb618c2360c7d50c610036360800c8d7f1afc00646bb8d76003235bc6b700191b8e0c586e28ebb11b43ae479980ae471a3c7c65925311dbe03791848ed701bc8c346858cb61a123afc65b22a51d3632d91548e53034c8a3442580e21092049c06b0125023e035808e8ad719742b5442780e2109a215c071085508c602b8230845f015c117426980de09a2130c06f04c1098e037826284cf01bc13343378d120cda33ec65b0cf9139e34384e689d31a1c27444eb8d0e13aa272c68709c9043602a810c811b01ac046408b80d6022a2b4c65d0ad115c632e85708adb19742b6456f8cba15ba33fc65b0cfd1a0e32d86828d03196c340433d8d120cf219cc68906710cd63448334829701b40a5414980da05220a7c06d029d0fa602c83e887d701641f54721880e077a38fc00523b91c761d3915a846b015c11a4701800a30b237ec00518411bee0028c1c8def001460846f3800a3032378c00518151bb60028c068dd3001460246e7800a30da372c5f30d491b8e03280db02aa04d2369c44d091119a6399817f8fa21ca20bec17f0d4605f228dc5f705350fb602c83ec88c7146c0cec19d0a090f8639087008727034c244438b8d321a8c1c6420787261a6c1c541df813a484426941398e9a1dba06bc7ef0df50276103800518320014612813903be4b4415c80d723b2001460a925f180e302c0ca836f07c200148ec8c07009e01a434391f502a606e438b87c70dd2027423185071865184e15080cd05d104e606b812d029a077c9688005184a304c09c85d31871182601383d08b9701b40d1831c89a7001460b41df8786077c06b440d841a44820efd1d903bd0f860d18c32856b015c8e240d78816081c06b426583de078e165921a8357162430640d7800a3064346869303560e4406b92d10d12078c68c8cc31a0e0dbc18d8aaf1ae6) (ReplayFast.packedGroup 6 0x236449488fd121e124c285879d0f3e1df43c484a709620fc41f98e1a8363016402b805510c2233c485881d117221e42d882ef1f2e3d1c8118efb0a1606dc0d880d907b61e7c0e3873d06aa0c3a430d2eb11a62334430850aa5d7016402b85b107ba408a430c4930f3a1e7c397877d0f12129c8d683b310de0bbc1808203041a082446b88610bea15c2974c92911fa230c44182ef0a161e743cf87a50e5e1e243ac8301046e0dc44878493061a12ca972c05900ae4b8e2a0859ca52f003c00e821aa43b4a5c67851b1a14a137e05980a109191096059801f0876137c21247f786820cda381c4f1030d1b7e8b283ec826b11ec1f640078b1e453a001d1b12435000618d826f000604d400080070dbd000e381921d0e461b743fb800300ed4b76045808f225b0d0c8964e2180ce019471083311bb91b7e15386dea5b70ebc328452b89c214aa96cc04707a14b4e075810c85b701a42e981e505aa095492582db25a907560ea92a0a59f1f6c3e085d4a59b1f043c952cb8f761cb22a6c6550e5a1cdc36087ed0a9a1992430c861235a214a964c05503b6048a117c057045e008405d52c18d120cfc352516d8d6645b2956c3bd254b14f42a952a189ea14ca94fc19b1a9534562ef8d150c56175494ed1e10d4d345668a84d4a533179c10683050e661cd43d687830aaa18ac25452978bce13142da83bd1a25128e31584a30ab14a263e58624a5031a8434f8183030200fc0474d1d8ad615a40248d1ca4ff1f6c3bb8436a4eb17f429f85d4a4e70d242fb8089053d18260098608a4df0d5c1b95269871a0b4430f52178cb2485a933ce0d20020fcc80152658f561f32930c65f24b71ac433f46218f961882928c7d5231e0c02927c53f22493afe1398ebe8fa7089c3e952498caa4492923c07100da13c42745245815a027c038806b0be6470a6a8cd510a19490624a92358fe61e3426b515186b24542919d1110d5148c6318922f8f06129a916c4f708b948a62ef8c9aa44f1eb4399522585de0c0a901c34700d601b4901522181e6061290cc209241f0bbc90783009a5734ac3455217a2ba1e3a90ac7e30e5e1e3a907c7370fda482a906c53d0aa9326e3298c9b241716f4333520389ea075c0c152018ca647fe2638c7ca3f716dc2aa51f5892a12a28f6c40f0bb5477618191d78e6e1e128eac011004208528e9c7db0d8e1872192c5e504a20c942eb87c10e8d1f3e3e787daa3a31f6c3d68552a39f0a7c8e6c0ab013e0ba28e3c7db238b1b1c31151558e6e45528e1c48d08b946ce178919a8fbf00b402f92cb0fbd462e0e7838ea30f01ac03684f5230b07440c151778d9212a2754c15b02aa3aa28b3c7c7100d456e36387da99a7334c3ea4d179a2e129a8acc6a3072945563f68666a2a7179430391b8a2a3179412887f324c60c7a0fec1fd03fe19428a7c1ef045d451e69183490119450e28280a309151ade02881e10d6d443e06e81c6a06709248064f87818603246cb4f7f819a0a040474d8983420cc40a44d8381a2066c05d4d7f870a0b8a6bdc47b07d535de15d82e49aeb11b42444d738bce32426b8c49509ad35b629e85589ad7352c05d806d22e123a66b588cb077a23a26b5c3bf0772235a6b3c2d72265359630f8d618d8e1fa26add2ab09ad1b7e13780770dbe4b026acc19101ba04d26a9c495225535463d087f49a9701bc16280ba9a8f03b48da41c7809e071a6a2c0d902b235060c881352402042a69fc0490ace086a69ec0a7014a183a049c56f0be617d40494d39833e039c0864d2d88e634b23b5c3310ed534de2eb834d049e0cd268ac7951016343e2ff86a685d7033404742e385d602941714753a31e1d4a680c4f70112061a608cc11072932ce88886a6995b13343424c9d869a31ea608cc110a6d324629d85549917124c25c84a89903089c3009032927315f43d987a6923f124c48f49378f42202a48fc4b90d5612a4488c77f100d23fe26684f50a61231635886a4907f17fc35447419a2a1f0c38680630e8220fc0328c908e831d0448f806500d2019c49b85d90f861e5464548a58bce1fca431c34d071d1d06488893909e2218c32d868711fe1a9446287411149231648889390d622314032806718830d4c191874b101a1aaa3a0c8630e8232040328063028a31040348067193a343c3ed48eb8f821762442c2c506d1218e032806706920d0c4318885114a0bc4192874702fe17ac659474189e21a1c48889390cb6019403388ff0d4a1ac447588c5030a061c0a281ad114a0d4c3a0832291ff17740348067126e17643e088ff1913195c3ed48eb80d2019c6448863011223ac2f48d009913244449c86b1118a018c03385eb05ae09e43958c8899030194034806702d224dc2ef85d90bfe1f0c3e08779190223ac69b841f0c1632b43ed4d379efe3e1c163860c9a6b1ac4697c3150d0134b61d383ec9a571c3c0b04d0f8f82343a1e9c6590fb50f261e4801707a534a63ed86c70c4934963e2872b2209348e067808e9a3f010c2228d1d87420f2a68dc67d0c7e15aa68cc2ef0e6e0c0268bc7830fe9345603480671a1d344e3be87a90aa618ac2534d1189261df4253491180d2019c48887e30f7a343e49b85d98bbe1762686c353064534262f487d49a0b17a46404d03828a0612680c937190233cc2ec431185de0d5c1884cff8fb61f042ed43a38c96))))) (q (q (q (ReplayFast.packedGroup 6 0x46429848e9889612220b5cfe31b5e05ac474851720c1427e01c826f04a5418608e8e3e8d731ae40984f538162028417248fb8166007c65a81de91d305ac7a98dae91bf23a446f83bb11f53d4e08e8e3a82d73f8c6d78f5302d53fae05980a1087a12227a9c3f3076601647f585171ea53fae02c811d25fd05ae7f18daf00b2015c0b58517023a422c849900707f23e8e8538f7325f53e0600f800f079e17cc1e5416b82d6047408d8fa282d701640b58f53823a425a0b5c3f91fd6148c293816a9da342f461b906082d705ac08e908e83d312242f985c882d70314002805700aa012c00f800f079e0f2c32e85f3085e10e422686a5023a05ac7c0900b1ea6427c768819103d13fae02b90dd204e43ec7b982391fd53f8e9748fe2a5f708e47e84fe38b3e06c449780b3014223e426493150b3e06c449788f909923f8c05980a107f24bec98380b30142015c7b9848d2622409297dc3f30166028424690da9fc7167c0d8892f0166028402c88f909924ba49864f258fc61cbc9124f23861a42fa78cd30f04723f8a788c05900ae407a757d0e9080243b26d7cdaf00b23abc78a4eed803e003c1e54eaf80b236bc78c805509be145c28f81229b5f02cc0508daf07f20fdc7578f231e3e2afc7924eaf9b5e4c146d783f307ee015c7578eed1dea4c0c7874eed8a2e3c4402b8f731dd93abe02b8ef91e263dcc11c8eee9b6302cc050848883d311940ab8eae83cf07a40f386c09b5f36f402a8daf1b6e167c97d8db1023e36ec2578db90a3e242a97dcdbd00aa06b409192e90a2e36e22cfc0b3014214242cf92fb091a36e297dc50903624bec98c531b87e2395298cc59f0166028498c848d1c754c6608e859f0166028498ac48d1cd14c4e29e85e10aa94c2e2a0856a9e8f3d1c70d53098b92171c2a0856ea60302c405085c90bea0b922cfc59f261204749805309a6160fdc1f993090b3e02cc0508057003a123481290db261e4c4611c8fe8a61f159c62e530b83624bec05980a100b24c32984c59f260202cc050805926124c2c200811d261b1234874530b83624bec02c811d21e54c261fb83f90b3e4c0405980a1023a4c1e24690f68b3f02cc05093090b3e0fe42468f1e8b3f02cc0508059260d166e2cf863f0b354c2605980a100b24c14983c48d1e294c161f984df1e1e015c77a93039ee63bae11c8eeaa60302cc0509301091a3c22980d303023602cc050930103624bea856d0ad08020fdc84c50ada12a0fe4856530380aa4ba40945301891a428a97fd093252f0fcc84543db86aa0f6a0b5c01b001e05ac0824f738ace4a5a757c063005a01e436b82250ed103f60ad80fc9d4b3a947b981591d5d3a960ad81551d494bf614882e0a5f7132c25f8914a5e317dc0448460a5d306c42674351815e006c0a5912d23690c7e24a84a70ef61e3493184d702aa1b8c0dc8351063d46c63f191ad8e5e0c026ead1ad1b2e05646ea51ad82b605546ca4c01841e17bc2ad40fd80f2300407e5083841217949284db5868636d2826c493235940c681888cc9f6b17d43524eed9dee08e47764fb38926129a48ec2ef123900c61cc803091a7016402b8e131f66090c7fb41b18ce606c2461c0571c2e3ed41218ff89107220c46984bb1215220e25c84c5119d06de0db88830b864132441c8c3097e220a0dbc1b7209b003c00e821b01620284174904d047208f426f8fc4836f170c0db504d814202c4174800f003a086c82684df1c05413611b84df1c59404e6b98f4da44e0c02494ce69204a243e11e906c912308f47a6430b84723f1a0d8c1b10616224441e48fd984a41d2461c2271251228e6129068907b016402a8e6f1ba212bc730430b907a02c405788a306160c541b48574861720f418a8055016202bc45c830b06d20d5c7ac430b917220f44518879047a08e4186830b1239228e05880af00ae0c5445c836906ae404a41ec1b10ce620f2448c05500b202cc050848d21ea3db487583f7095e233a41ec05500b2015c85590a5212e3d4c80584af107a197c441c227121d20f68558059212e01547a984af01621a0435888b9184a0b648264673816602bc282457580aa37441868e4c836306c433d80b3015e14148d841b1896e02c40578575062a19cc08e811f06d220f444192e90361220e02c80570b3e17ec97a88bf10fe0d5c978483d8ae6089c0d84575910602bc0598505096e02c497d883d06d2420c44888a307ba15d2451c357116122461ab88c2910702cc058805900ae197c307859e907b02bc059850525f612dc358925b0cbe4bf4841857511220f7449488fd06b2228c285833f0f3a0e3c3be81cf191620f407b8882912302bc059850521061ac425b88cd11a60d64448850b067e1e741c7877d039e322c818c82901ee21ba2bac0af0166141402b890b121e142c3cd91110d4e15e42ba9030a5fb0d3497e92ff07ba4be448552ffa5f224a297ed2f911a54bee02c9096a5f34bcc35552f78c021a9a97ac6a725e71ffc40552f185de1aac40288070e5e1cf4180830f047208ec72752ef86ae1aac976c37125d71d644064f47846e38ca782c00f003a17cc2fb821c9a030d246804db589e205140c048d980b2015c1fc8241203d218605880a105d1207627886a48b633c146da82411de10f6e02b8e0d1fea090c7d84355847a08e47de41b7844e23620d8c0570362) (ReplayFast.packedGroup 6 0x2c4057884703761c4c903830d1c8e0ddc1b0831906521b8c6ec484780b2056c6d180af0142016400d800f02a60554423808a9817056c6054e61807a01547828f1101e6048c02c85171cc13c4602c851f1cc13c1602c8f0525d2397a782c4bf0986399e0d8892e9cc7016472e931b1cd9387629386a51c3302cc0508451091114ce02a8dcc83d31a5c34f81e90a6538266108c24981f015c60786f70d4a07a605980a103d13816139807a9bff14a426f4dfd8a8215a23fcc2a90ff137d69808def90c230861c38c208d931b243324de38c02377e1ab86a89baf02bc00d91b50686052a6d7c737060d36a66d48e3907fa42226d4c3f707de38da6ccc1b50a21312611e906491fb199c8d78302909702c405786b306d1204611e904a8fbb0fd41fd8e508a3b01640b5917287030e04869840121ad0e061fe83ff21e50c2e1f983f907ee43920b5c3f707f243da01ec0b11b5e3f8c0b5803d0a3a1f741f983f710960c2c1c090a3227a14da1c0c3f307ee212c408851d000a01541c088e90d4a23f409480b110c90e0640880b3016202848468c2507021222425c83d21c6145486d430b82d600f43ee83f707e6015c185901b047a3122185c16b007a1f741fb83f900ae0c2c816823d20ed0c2e6d7816b007a1f741fb8057003a212c7fd930f0615212e6d7816b007a1f741fb8057003a212c98782431f6d23f628f81192155212e11e803c902338c46a747dd9b5e05ac01e8059003a1f747578f1110220ff478c90d09023016487447dd82d600f402c8057102240843ee824121e51f7601e816b00b220447f18daf1096358c02b9021212a145428e80050162007447e82391fca08f43ee8c5d189a17d443286a491fb05ac02c88111b5e00f402b9021003a4c3c11c8fe490233f8c6d7816b007a212c28f8055025200f420083fd1fc636bc0b5884b0a2a1474002805911fa435c6b488e90d4a016402b9023047220447f348e98166028447448fd807a0ff47f18daf02d6212c28a851d000a02cc05880a100b2122447e8d491b32313461283818702452c1724d9980b2015c6c9c23d202d23f605080b309123f8c6d7816b007a212c28a851d003a38c4987844b11fa30ae168823d11a523f600286a500b2015c615838111f930ae02c805710c223f67fb88a384723f0a425c51d00b243c484b83fd21aa43ac85e90608a3b02c402c86b3109623f4615851d114530ae02c886120c923f635980b107ee216428e886120d9216647e90f49097015c42583f7047a40ac28e90249097016442590970a3a424a425c6af0d660c5a01ec16b1fc636bc02c803d1cba39a471d80590fe2015c00e83ef1c2e39b472a930f1c06212c3598861046e38b2427d2090ccd212e41e81190a6d20f600f800f09e60f2a01ecdaf1fc605ac41e80550a3e04a405980a1007a1222423cdd90b3f0d040a443279cc60fbc72d403d9fc636bc0b5883d064e00f402c8c2b183e0fbc60d403d8b3e10bc28f851d0a2a366405880a100b20154025801d108e397c6e78def1c0a395c0c6803d10961a947f585f708a2399c17282631b5211947178859018237d4129484b9c0a015c70c80b110ca08dc71748478b3e147428a8d99016201644238dff109644ec4278e2910cb0e04612484f80ae016411b8e12909701646ff80571c2602c405085f705ca08dc71448478162028402b83ef07ea38446fe8e5b10961a942fb82e5108d212e6fe86a12612015c70880b101420c541748847846e389a2cfcd990036003c00e8f050fba31542cf913a864f3f8c6d7816b107a36642258e3122760c9c408c01b001e00743ee859f86920412193c59f1b5e3f8c0b5883d085e10e4226844b1c620c9c40880b10142211c174805910c9211e6d78fe302d620f42258e311b3244ec00d800f108e0d0c0824847889a212c6d78e3108963f8c0b5883d1b3244ec00d800f020a0d2442348118a3e147428a8d992582213c6c988109b3302cc05792369b27145400e916d0fb9213e02c884f22760e04432ce331c520fd471743279c62112c2268439085e3f8c6d7816b107a147c28e85150b3e015c02a801d261e0c9c9608811109e44ec1bb83811c4a382c1868dc6909f23ec20c481186da0b444088345054520464258f870162016402a804b003a0984408884f10b2364c6ff8dc31bbe38040c6886508ca47da6c9c05700aa00dc03d86dd0e2e08dc6f08dc510cb06340e0485980ae0aa41538e08909f015c6cc82371b35212e058801d04d609846fa8d9904da3672193c01d1b5e4c3c718844b089a10e47f1816b107a147c058805900aa3094981913b10960d04193884f10b2364c1398dff1b8612bc702484f85b2213a42ad15524490c9e02c805700aa38a47058e2f1bc6371c7158d9f031a12bc034846501820c347128329064e375c70e82af221d212e6d78e3108963f8c0b5883d08724c0c89d80b1184a0074987844d0036003c082834904c2211c98288591bea364a423c8551096211c43286572546177c8ae4d9380b201546d48da3095e364a6fac26f04e637d242cc8b905ae2162982cd9f1bee09c470e5303816202bc3448367013938c600f800f0cba0f3a41ec0b30162028402c801d1cde38fc730883d07ea0fbc7358e751cb24c3c85e90610d2e1a6c3598c2511721224718844d05ae0a8c42c50bd803e003c22483caa0c3)) (q (ReplayFast.packedGroup 6 0x7c00785090a2e147428983cb085e302c1868ed7186e3b1a28ec3db0a270c347684453818a07a403e83f3007a00bc0db805709be145c22983db2039114e0db851700ae40740db85170a12063401e8057003e003c1e5842f18163aea0f4c07d02ce06dc0f492e9036d07a61f981e9107a144c86e41e9899a0fcc1fc81e908a6218402b86e288a71474002805708a61b8e838905d1ff23dcc11c8fc48a3b38c46a64453984237d47c090de83d30fe41f982d100ae08f481488c31ee640620dbc03d00fa03cc02b81b707ee07a42299025259221844874453807a03cc02a8123007a03cc0f492c90a3e06dc03e83f70162015c815823d10b107a605980a1091a01f40db83f707e6436c02b90250a3a3dcc98841b780fa015c22984af03d2147470b86e31216132c0b38915062a06da371c07d08a60fbc0f48e55007a12bc0b380f3016220f437189150d5e14dc96488b905b244f471646e380fa114c257887883d300f4229807d095e07a426f81d10dc620d243cc4c911e51b8e257887901ee23ca0f4c0f303d1114e01e80f300aa048c73480b30142114c24646d386ea144425ac7a10ead114e28f8e6e82cf059c71d80b30142114c2464229806a018c06c818d0706030436d86d70d7e08a43b44453896a00f407980550a52049a1edc0b301421b4a0b3c05d02cd089600f800f08a60f2a0b3c07d07f2016402b816725fe3e8c803416780fa0fcc1fb84d3016602c4050805702ce42346939001047208f47e6904505ca3094147848d0a4645b20b3c4d302ce088c7b983da844723a471880b3016202846128489091a0b94224916c82cf01f41fc80b30142059c85081e7887212220b3c07d07f200f402b900d00aa3d5402c90ad005e012c0348465073a37fc7d2818d0446089491f407d83ce016403e8167016602841f2909283cf00f402a807d01e6049a03ec16700fa016437188a311a6079c833840120d6016402b8ff704723dcc7e141e791a6228c0b3807d00b2015c0f388a9080208f48114bfd803e003c21c83ca83cf1b8c0f348d3914601f40b386e31bfe234c0f3cf7303cd2366139807691a71b8c02c805711b2408c11e906a914701f445181669153016402b88a891471b8c02c8057023e313445188a9847a4082451c05900ae0ff46c946e3870a21820bac1750d49059e02c81671f3e1b8c7cd805900aa3ccc02b8f95061a3e9c61b8faa8dc701f40b386e2901f179c34546e380ae016411e8f9482cf059c407807d00b2015c371480f82ce016402b80552126407c7b2886106f23c8a371cc49203d0a5661082948b3f02c4057832906c112d601e80f300aa0482201c0af0142006c007816f0b3e022a0b3c167031a015402c8f67007a03cc26f85170245059e05980a102ce1232111c0d904461afa14ac0b101424bf20f3cc2b00b2228a0b3c07d007a03cc0508059001e307c38a81e702ce1a848a3844d03d2100c04584cd05220a542df9309185641aa201c0b101420164007801d1a020b9410a88d283d30154091416782ce031401780590dfa015c02a81e91e8233b406c88a9076a40820f4c0590dfa03cc02a823903d2048c1dac5231c3907a602c800f003a315466a41e780fa00f401787130db203cc02c805700aa012c3718c4f03d2203c09184b7099a20c441a88430cae124c2e086650fd21f843b38787080612d41dc83b501b20e0c35d81e71d711b8e03e803d018a00bc38986d9016602843718c5317fa01e2469cc2b1147228c4694c538d461a7435080590dfa02c402b8ecd1d7208f47048ec48dc702c405780a100b2015c00d815302b63a9475c8149047a0cfc1a086e2983f142403e803d018a02c405780a100b2006c0dd81c102a6056c1b681671d4a05240f4834106523b541b786e385c23b120f4c0af02a6006c02c803d00fa059c752814b09da056c76680f30dc623a476c83fd07fe3b7476f85170cf607a2371c05500b2314c37e86a50a4e048a0b3c15502a6016437e80f3015e028402a801b001e0234279844d02ce1b8c0a58ca11a92307a650c0a1001e023421f84f300b21bf41fe8ca10c72358c28b84e499430284007808d09e603cc02a8c1f9c3a048a371c0590dfa32847c18e1d07fa3e120b3c0a102a6003c0458155015e016402b801b052a0d040a48f7904723df203ec0590dfa00f405880a100aa307c71c8dcb01b2398403e8e5f02ce37a40c6810b24561c546a28e5d0a461b8c06080c91b4638a470e8e1918424bf2371c5230a12016402a8dcb031a307c37e81bb0dc6056c70e8da29a8b016426f8e5c8707056c1c1488380ce079435d4847806a0e0e060807882cf016403e811f1cbd01f602c80af0142007c00788f3098a12942648e510796220c0b3807d09e6077418a892e82cf015425b80f3024501f67c08059183e1bf403e86a507124534357891480fb016402a8dcb00ae384c1c1884700fa37640b38f0480fb016402a8dcb01b2042c37a86d9003e003c1e5842f00fa3c446d1407d806a35140ac807d063209ac1a5488391e6007c0078059094a39441e584c509ee3c6444180591b4603cc6f4818701821b8a441c1d111053c6600f800f07960164788c44d1cb9398602c8e611cb93c161868e4682cf02bc00d8166908f016402a8dcb015e006c0ca81911c8e37640b3c16706520522371c05900aa372c0c680571c26) (ReplayFast.packedGroup 6 0x12c26f8f431ede19ec6fa82f2809710bc14880550dda015c025869f0d3213bc1a880db089210ec79f8f631d363c9c7ad851300c611943fc8f4881b710bc02b805503c23d0c7b78e9d1e5211047b980630706036c7b481bb1e750896173831f044a113c0f0431f8166028424683f305220154376805703c23d0c22a8def05e708f47a542e78166028400f800f0553121c1e581e0852b13dc0c342298076015406b84df1b9907a60ad88d881af00ec0b3807d007a07a411483f301ae0a4429185170a4e015437686a511d23d82148c0551c62321a06bc5170a5202c4057805505220a540c5818f1e56035c7ac429580aa3cda06bc32901ad0a461fc852900aa015c1488f2d1e72144c11e8f2e85230fe41f9805700aa0a4414a8f3f1ec6144c11e8f48852b015402b83db1d3e3a5c289823d1d310a46062802f0a12302c2178db0845307a428b8055007637420f4c0550076373403e803b03c2015402b83f91ede3d0c7b982391e75078602a853307e63d720e0c495094d06de3ce85108137444c88640998bce156a01dc1b7007a059c03e81e90076026404d41bb8dae0e7435b40fd803e003c1e58f8108b9035e1bb83668137047c02b804b003e003c0dd80d71c2e37b404d842f0795035e0dd8e310766047c776842f052200d403184b701b2015c02581c11bc2382c70a818d02b603041c18465073a03f436d86d70dba1bbc35f80d70eb61da438b80fb05e61054153831e8383012c1b7809b806a018c06c818d0182026c1c141bb823e036405980af00ae012c0dd83db1dda36946cb8d9b085e01a4232839d031a07046cf80c905520f6466c8dab082a145c61f41c19c620a420ddc425023e37b46d381bb1c5a109473592e9044a38c428c8f81052a1a920ddc225031a399403480571c2e38c406c804b01920aa4371830d1c924ba4284884b037607047c0815506da1a942cf8ddc813300ec00f800f079600ec00f80b3196a38c40b38441088637bc04c409b8db61b6491583d90216026c1eb8228813300ec2228bfd03d202640318da6813300ec0db8bfd03d2059c08f8ded007611142178bfd03d202646d341b989c2052a04cc18d03d200f406c807d00ae012c0ad80c1108e1b641ec8e17055238b201dc1e9036e059c01e807d05ce06e40f084df023e0dbc28485171cb20e6401d8db1031a10bc21f840301320ed2201c0570096100c70582291b3d100e0c680c9076b302c6d5436f89be145c6f8432b8a46100a0f0c07d036e07a40dc832b05ce059c08f803d00ae07841b78e11061a39121b7c05706de37841868de486df015c1b78e25061a382a1b7c18d07e2036402b804b01920ed470d8e0f0cf60dbc15586e312ee07021dac0b301422afc2ba41e180fa06dc0f481b906560b9c0b3811f007a03640588057009600741da8deb1c2a394c715818d073200ec06482a907b2481c36c86bb1106078470f8e010a3a1dac1308ddb063205546ac451d84d60a1c62d8da4876b059c21281b703d206e401e80b1015e0ed41bb851d06c21a7434d86a10142003c1a092dc8a3b1a8c350811f0166028422f84870a2e147472c41c7831a03240e3451d8d421a8c22f80af0036003c00e88df0a3a375c19484e50292192c1a486f5842a15ba28ec0f31baa05f441883b910590ed603e8167084a06dc0f481b9007a0ed426f811f0a46145c29384cd073a11946d8842f0a3a0fc46f880570dea303c70d46f5873a119402582291b55147602b804b1c22379c1148da0876b137c28b8c310769109605880af23d60272195c0b3003e01a41958cb502a10cae212832b00d202cc050851d087e308c1da848c8a3b0cac05980a1090e20641da881b0772306a212c32b00ca01a403180b30142300c3748d951b4a10947f5848d0807149c352432b80ca018c03380b1015e006c00e84031b2a3674195826106920522201c06500d202840078403228e10fc6ed43d98dea0f6496a41b980fa07a41738e2d036e059c01e87151b4e20d428e82a9023e37b4064830d1cc619ec08f8ded031a4c6c06c804b1c921c441be85c90b8e150440b81b90dc63924032881f1c42204c9458814902f04ec61380af0142006c007815302aa022c04680931bba0a5c277814a8e23063406c804b102e1b8c38881c0906b07a417382d91c591c5603e81e90a3a0b9c71682a9036e059c08f8ded0192063401e80d90096018c0ad86e303761c4628480b3015e141473546e38e2a1c44915876907b30f6408542e783d206dc0b3811f00fa00f41738ded1cc6063433d93011ea62184984826b06da0a346d3803502b60304604451d80ae385a173c51305ce0a46289811f01660284244848d1ea6148c28b8527099a17dc14842e7986a0fc460d429191f602c405780a10036308435282e706920a441a081491baa210c2dd8e748a2723ec05980b1014219ec6129301091a1724172852308a719748b641e988a607a403e83f907e600140db8167023e015c2898f971f263dcc7c5822304863e3a289c45303d201f41fc83f3000a06dc0b3811f016602c405085130a3a32f47d4867b184a4c042468523184114760028e3111d23bb42248dee8a27114c0db816700fa144c08f823d07f23e7411c8f731f19144e229807d07e606dc0b3811f047a3e62229c1e900fa0fcc01e81b702ce02cc0508453047a12340c680c5005e))) (q (q (ReplayFast.packedGroup 6 0x73c1b4463989ce18e43524d199a321a2a6e5cdcb0bde17b44f84dcb944217c45c849ed8bca178c4f64dc780ea1fd43bc84349b8b131c64ac0f71929229e1ab88a69b870b4414d473186ae1cc26e0c0f71b631fd48ae83030f0636ae31784aa9b4f080c1804da5893e051c2734da38cb231f26d0c3a708e6109a6cec53d0bc2457c2aa4d9785de46c26cac53d0bc24b3a65bc689196d364e235848c9b0732c423584609ae702dc1b442238bfe088a6b6c0271961358e1a288c49533194c32a8a9891bb00bc46e48b1805e22c26b0d3090ae1353615d82689a9300940138269017232c2657c0b5016e32ba678d2a919e1351640592f69a8303cc9514c85825a3212695c0252369336e2df861c803f007c66d4d278cb61abc3524d1589822e7263ac5e118e933fe0798d0099df071405d4ced98e603cc096818499b702cc6584cbf892a13dc614879125521dfc3ce8cbe99b319648d94cd58f061eba2d3c5a70c4e18a42ed92cd09b5169e3f98cff0f1a169a65ec3af074215a20ffc1ff03e215aa657c269005232c2652ca6b0e2e29ca63bc4c718ee30a2651c4bd179932862dd8664992f0ecc2b44c95a21a20663f1872f0efa2062649d1d70951324610183b30add321e069848c8e631cc49124c7f989a2f9a62dcc29092a131c66d4c558b8615042cb486190c212a2629c5c31bf931368938c2898931f2c30e4c3198524aac97b4c2b8a7a0e022cbc65f0b2d309e3008b2a984718045de4c1fa31e0c1a60dc3571469303e8838ba0981b13042658b3a855320d425d8a7882d705ac1544c0b892a31cc8ca84a698134444293440d8b721032601c01704350dde1bb812897fb0b7c15148c58cb6231255fc3dd0af526f60f8856e92ef0ef48be4939a2d61682490c04908c1244e26284b916a1234e32c8bd30bce234a487cf252219242e3c28737244923fe2ec88fb8bfe23e63e088090d5123a61e382130add237e07b84931321236e329865714e9236630086a891a71f548c7922491870f1c23048b98b663342454c4b917ad228e017886e912313142638b68911317642ef8c9291070b64694487985760ba2433c7e30cc920a6017882890c3475c1834859805e2332425c6551029211e2da871490872e7425f8b40907b12fc5d04835898a12e4526483183ee0b0c134482d898a131c25c8b52903f295c54d90ef14fd205e2ef8816903707c410d48158bc2205240cc4a90c5e0c0a40bc5e71345205629e8cfe9027195c07b8d2a8ff3179c5fa47f1898a131c52c47d18926493a3bac5e70bbe2a5a3b7c5a52025000615580008ed71a2496e404b8b4a012a0f4c0c903d1121e23791428703179c24343678bc20d9a01bc0371c090c2e18583808e2f17fc68a47158bc24ab2388c1d111fd1b8e06a8d748dbb0afc6c146db81ba350235fc03518b51aee24d84dc8d6f194c88a459f89e2167a34ec1f90461059e0d181668373068c0dc4383806a0e0a310c4f725e118362f08d6c8c17177c93a452786ae1aaa002c0050fa11026032868700d232948ba8ca300ce325c9688c95081232bc322863d0a4d053e3438689029e009c8f980b71962068404e4413815e1a1c05984128a6714cc305808e84cf10a42138029075a33bc133460b802a005c13180b9084d169e31584da8b3f05142744575828a139c32791708a9301940338c848a67029405382630052109a293c5790b421d02219c433087505860b080f7120514760348913220e2482281c20f04f510ce28e85030bba240c46d806900c60ee421987750efe45f4489452383ae4a8228ec06900ce17642ee8659192514663ed87770865140e32c85dd00d2019c28185f311de324c2ec45038a0619642ee89331926144e03480670bb1140e2ee85190a2617dc28188ee8a3317740338063041e09ec39586590d15144e2ee88670a0731fc29e87bf0f56121e10691fa888718940d682d1072910ee21d844310e617dc24344438a0622042ee806900c610cc3b887bb0885140e21d85f5090f0b54424444398fe222221dc8890bfe10ec42485dd00d2018c03382790e4a1eec2ec443b8bba17d4440888918fe16dc3de8620884b169c10585ef1921100e15e823287b70094009821a87b3032c4de43d783de08c21dac6251ac219921bbcc0d025508b623b822c86df01140824367877e35b21a8c5df0bd2179c5c8432b8bd627fa18fc0d501a214ba179c6010bfe2d920b5c16b0fe10b9e8b8827f0fdd0aa6736816b82d63aba148c5bf0b7a2d8a144d2650c3d0a160f88218845319441d282258a9200aa111d1bf0d4d04d62c3813483c307dc3b741bb8ace012410c85c9050a0a2433a832b0d4a1124242416788ea138428140db834a0da206bc60b0172183203ec6010d52201c39e87b7061e18b42be404b8a7635cc3008938807b17b42a9403b807623e426088f28077131c25e890a805f01540178057007601f401e83f71e8a1bb47b583f31ebe088c448403d80aa1bb402b8dcf1b8a0fbc1fa8dcd1b92374c1118dc71ee608dc6e1402f80aa00ec0b3807d01ae00bc01e811f1b8100f605980a1003e003c15483f3007a0154025811f1e69012e02a8dff08923cc201ec0b3014212341f9829107f20154376805703c23d0c7b78f730cf637d479d82371e9500be06b805500761bb40b3807d007a015c114802f07e60fe414882e7044a) (ReplayFast.packedGroup 6 0x3862512c59d0b32268623d916a927302d40d49192920319742f98e1c91bf0b5c6ef835725d913563f9878d0fb61f0426c84d5025a18ac2ed9255049e3b32469c20324b91cfe32c87d50fb6463c0bf83050e7e09ea448c17f0eaa0dc239fc073244116a61ba844181e606b40c043ad88821cfc2d48a25075a33d42208f29080e224472883bf1ca516a627b85a908821cfc1a188df028a15d420f84e70c9e0cdc76f834d003a378494f818101e6247c46948df880e1104794873f189a19647918e50912311047948407189a101c728820f0b6e458239fcf290cb227fc5dc820f112213c42ba873f04cd22462038c0f17551cfe27b890113fe0d0c0a28575083e139c127864f066e0d343558de1100a352c393835f220a2c2a2d4c4411e5228747768bea8a33197c27b81450aea108420f84e703c204bc325893888831cfc2d483b30cb2101c22089f10a3228744d08dc7171d110639f85a90766101c2f9844108720f1c6188c7f11be22446d281050bd6252407b8f1c91bf31fc48986590faa1dfc1d98d1711be12b263fc6590d120cac4c48b450fea1e8463f8bbf1e5606d42874c7f899616ec6464c318cb22ecc50e89a10bd637024c8c20908691cfe2d483a1080e28942f98df113221cfc448c32b0bd6279450a84c519e230a239fc3a1196211dc8ba865d0be6387422283430cb2101c39f8c310d62224463f8cbf191a16ec5ab4c31874232c423b91750cba17cc70e8439080e1ad462a8ced18623132676cc2721f930c622283b30cb2101c16b8c3101e61f543f9877f0f1a12b461484c516ad30c61a18295035a19643d1875106e91cfe5a2873f1c5526462d483a1144a19644c84a25885613c41338574932328742f58bb306860ecc20385f3088211146f88bdd092a1f543f9877f0f1a33b425545a9986219642038d450b52146628c89f10cb21f548c78c5b0fea1e844c884b90a1514664f889ff16e6262403a85188b5335145128c310d1213bc2f985a90656376c2f58a271b9e252407b89d7036a282c25c91a89bb70cac26385eb192a25222d4cc31144a351427785f30b523cd432c86890faa1dfc6ee833f118a269c07b8dda9bbb351461885a91e6a19643d187cb0fe644443ea877f0be637746298f3b19162c4c5ea8a0b0c020b5c3114f3b81ee4bdc4d24ddd934e03dc6ee4f358be619645df8c530fe62ef488892f69e57373c5854d4598622ecc4d08659143a17ac3ea918f18b703dc9124a2598622894214842b13e2029c23b8027002e022c0828c5b1e6a3caa62dcbb3143a26845c780f700ea3a42512c4070be63cec1958c5b0bd628545138c2918a61e546a28a2498b70cac2f5894901ee316a79dc5f3080e16a432c8f3b1e7e31fa79dcf3f177d303e3f9878d181d30c66188e3189e215d413385f31be130c67188c31085227c423b8f2a9c5719643668e2a9e5745d420386590fe644447158c7f18aa3cea715cbbf18aa3ce2618cf2b0686197434485f309ee1a94715832b18621ac47a0c5eb144d30c635a8c53080e17ac50a8c31144938ae2038f410d622efc7158be69e83101c35a8f3f98a63cee32c87f322221e3479c8c2925ee2f9279cd2f7177938c67958e311e6b19644f88f349c6316a419585eb1c6228522d4c6590be616a46684f359e3231f2795c659080e2f7450e85eb1e553cce1a181cf1d8e0602114c68900560bec1144f318b663c922d4c5a30b7616a42b4854116c93cae7958bcc9e5f0e8421549f18bd217ac4f84f2d8f121e42795c49b22513ca62f585e714413c9e58e8a1517c2247616b820f12393c9633391210fc618b48d64f23841e346278cc4c109962d42788c815142d3c161ab8b1e9ddb083c75d4a959d5e2a5276fd171066e0b141314ed98c860cda76bd007047a38ea76ac65319193b460968ecd869a0ce21fac3fb07ea4342763c0f324493b160da926e99ef1aac0968cf69d77196468c4eb986ae44ca757c60711f249d24dec9bd04c53a9632c87a29d3f126c4fa46c58d8a199a74ed1071745375e1688dd69d37126c5d14e99a20e29a274bd1e11c3139d6106891c9ccb0ef43d7c7af25491c561de87150f5f48bc3d74e638cae1e8a730c1710541313632b8c4d1429394e32b8c4d1711394632b8c4d17c126f62a289bc9c63101c63b4e2b8cae31dc63f4e21877e345a70fc4c5077a129a70ec6892259383e3c687bb1c1d386e02483ce9c33181c3534e15892a345a665c2ef0fae332a709c20b2241384625191248e6306d43984c5b942a316c50e4e0fa4ea30a45434e09849e31d2702d1dd0959324e25d849319253806113857e9bff17842f289b499c715c42b583c719c537f691383069beb4bb46ef4df1868613bc20f81450aea139c325864f0fde0cdc2b782c5088a098c0c18de1003a4a7a6f7c64d0fdd37b6101856a9bd7242c6454de98926379e6499224969712f42648b4a9a2f195c68b4de5841e365e6cb910c8c731a241a181450c71378604081cd0305377632b8bf10faa1dfc6edcc8b17ad37662f7915c9baf06b41ba4dd58c0e2a3a40ac20f086b0bbc1804367877e178c32b87f50faa20543bc87ab086a09c41b3457589e20d0c2ba4dd3875a4b6a6d7cdaf0d1537463ed87c124e9373e19f88c493db12f42638bc8935b17844f645338bca178c4d642678a6601c41338343028a060c05c80b72326)) (q (ReplayFast.packedGroup 6 0x10d48bf823722652e6e32c924096db2e945b6911709362e6a7b0c6591be234763fa8795176635c45ee48bf9a3a3d842ef85ff1ede17fc32c8145068617cc2ef87a3100a31940368ddf117e371c354856b069a2d2a7b7c6590f461f2c2d1861c9ec30514096865917ba287424a85eb2469347632c89f917662c1c19582d70bfe456c68e4f3399661f2268ec61f0b7e2cfa00fc01f13e216a446d8d1d14ea2a4c3f8880299db0d0c3309281164f029c28245a982e613c40a2801f13e216a432c87d5231e3cca2d4c659003e05cc1a1814509e234746768b270b523d8458a8f638972200a7b0c01f068605cc0a28d1d19da2c9c27886590b521e8c3a888030972283416b82ef06ea110471545a999da196450085a916193cfe1b49192964f347400f8ced0cb205cc0a284f10686287c2d48b269d3311d421345a985de0b5c3d18e2b0ea216a2718c3b922f934760b9801f192234741a689f124ad34761a181450cc20ce403791ab232532460a284f11c6213a2454cd1d074613aa0b9c01f02e6236c29988a9151629ac64f8a76915305cc4548a75003e299c46d849522562a72454c01f02e6236c4548c911d32131c7b14e998a66296c20787f50f2a3a62648c53323fe29ca4f9c2f7001203ea4f3c5ff113522a65368533193e29e20b9c01f13ce33b40b986591ece285a0b9c659192212540b988a9225627ca74ec2ef1c5527ce32c8ced0faa463c4c889f2915322a45f841739922196467687f50fe644443ca83431d3a35c479f81729d3b1fd43d0850b17e1324632c8ced0fea1e545df8b75081e3a724f3c01f13ce27c46488f611edd3dce4e78d3716353dbe4f886591ece27da648cba50cb2327c5e049e7803e279c7b784c71922368a7b7cf731ede19646a94f6f8cb237c47b74f739be2328c6d14f6f8faa463c4c889ea96f312f45bc4d37a2a6181c29f8d3693cf279c7af8f73081e3dba7b9c6591ece27fa7b7c659068613527b4d2c71741279e7af865913ce3d9e3ea918f13213d968d081c09ec714cc63e4c918bba32420b9c659172e135417781730b9f173c3534c91892a1964177910d0fc61cbc3be87d70602070429c8c909ec3131c6d14ce199c207027afcf5f0be2178c4ff4f5f96e617944f34f3f881e30a2299c5331e7e26da7aeca5b14d63296539840f1949032e0c081850196023a7adc01500520f2a729c6f50fde15aa6f8cdf10bc617944f54df1971e17c450e4dc78a8a150c7954d1f86861bd42f985690ad60f148bc8f2a99b71874195c5df0655230e27b85f3010a230a632c4f70be6005c04283c71b0530362ff8cda96974b5c10a82fb066920b6177830e8deb19342a28ede84c70d0c19b833900320bec13142fd89ee17cc32e86890ca2371c17e9165196211740358ecd015e02c41b4422985a60dc20f0c7f10996292a00fc343003e051407e866109ee17cc28280ad0166107c23c847d045231841e283c70c82192c327849f005645c40f081ff0b42171a330c0a9127108a6237841f08ad03f62f98df10b3d02860358071013e02b48e140818926345a00fc6f5099e24043308f5d0102007c1be8228803f0f1c1e284f70be60d0c00c8201066a0ce417d82fd1d9a05a48b280a1003e123407e4229839e08a402a81288453073c114806d015202ac0568c6484530f1c1e285f306860804766822922e1198627e86f50b0a133c1e383c5120213dc2f983430cba1a242b386b51fde42ac1be8c2100323d7c83a82372055162e27e90aa803301b400c8f3a8b0b2d2c4168c0d1eb511fe2ff861c871317fc8c142299a7204a2040c5f30dea0f141e3834309ee394c04082011eba2404114837d066a193417d82150ad508a627b83431ec108060ff826281030d0c27b8e531eba13f437a83c7078a24042ae85671ec60e241be8181030e3d7c09e80811a3e113411486430cc216142c5833508fe080413142298aba08a42e34f63868613dc7ae8f61899e3d82114cf631e56006c25082289ec700942508dc69ebf015c0f08b5f9d9a0cd2100c01d0402097c05d42298cba371c114916500ae0164058860f0b412d2e7af8b4b16bd3d860e781811a720492131c2631e553d7e5cd8bb509862cfa7aec6b512012f3e03680211dbd2d7e5af84bb179d204680488111c7926f605089bc9eb72e8c25f8b46937b02cc00f848d08ad1bd62f989bd0052005c2a186f4937b240435a84cf09ee17cc1a18d8300d602140408f5b08ae123405989bc9eb717cc27b8d83010a01ac4808343003e32c44decf2b1d9a02e405b8025137a043419a917106fa05a40934cf199e24b1a7a9c53f0bfa175a7a5c9b1151228f454382d70bfa41ca7a4c4750a09098e05882629e8b0d0c76f8181030a00540e9808e9e87066c0c04f418b76295a79fc5f114c93cee19b833900de3b3279ac06d00de0ce2795c3431d9a00ac0a08ede9d9b0bec17e802a9ca701b403581849ca307340914e2b8cb2466a6f7c2d7144d360e6c1845e9bbb033c2464ddb8bfe4bd26e3c65d0d120bec2a286509b83103c38b4da58a7e181c69b86a89acb177c2f58a149a8b177c7a04ced99da178c2f289f299db289c2f88b968d07170c34149f18bbe27c265fc12d066d1b7e2a285410dbd32362ff840f224620fc2ea824f069a18ac19c812d222d31fe2b48def0ae131366b28666986308241804c0fa222) (q (ReplayFast.packedGroup 6 0x17fc85745a981420bf61a1814509e2324433082fd1922007c2788689068623140a286610a0a029c0e79280876b16f416c83b482e711d421440a1814205ca26fc2d50c3d1356235842881fb17fc62640a1819602842d185c301fa1ac448089f11eba135452f8a911506103c6ea8e0f0f92187226ac4d514ca295c2208a8889ab27c41c440fd8142170c2d180cb01fa240433a84d5152228fc53689b30bbe375432b82d70f9d135617180d709aa28e419589af14e617fc16b8d211a51135617180d709aa26dc52b8a451536131416b860120f1135606b85ff05521314880913921f10aa632b89ab146a17948ad910a81fb02842e185a301960d0c07e8a9114da195c7b740fd890a27c417180d71e96137c51b8a5b0cae220a050c0cb055202845488a3f14da26cc2ef86570b51028615480cb014226bc5398a39065617fc16b8f330c45028615480fd0be613dc05087d10766032c32b84d5151226c451e8d650b5317fc299c2d7238d135624a84d5098a129c3bd878d1ae206c409683c689ab195c065886f1356295c1e385e5025a490207ec0fd0196296c32b80fd0552032c2998b9b146d03f6065834301f90dd6262837481fb10bc29984d5152229b407e8a8289ab10bc29984d509bf32942178533088203f452b44d594d6293c32b88a88553032c1a186b1120214cc26a8a5114be29b454183b905522a440e087810ef61f04888878d1919135626a8a4914b629942628dda89ab135426f84411949137e6e08a5689ab29ac52783b9098a29dc1bad1a122f903f6207865709a9032e1a185a901fa0dd43588901019605143f78643088511061dc84c51ec9032e22085a901fa0dd445f84df0d62240455b812d13e2032a55bc659156e3d7c5d587f30f1a3da255bc659156e49042f889e51ae20ee42628af98f221dfc0e04ab78cb22d5c4f888a9898a200a26fc4410cb2178c4f344418b5203f41ba88bf0d62240426f8b7317120bbc4f884950cb20d0c89292550fe614e41a6878d1ae204b476c844089bf1ac448084de913f444468746f58cbe110e18a925a86eb007c07e88bf0d6224042e185a3068627c432c87a30f9611fc32c87a3100a1f2c3588f390c3a0bcc26283150f461f2c2218d5081971964345873706861bd43f782ed1c560c0407982030ad615b434f80cb0403010c0c240fd803e0d0c07e820109e20514648866103620f1c17d864311521a5c676867f023e19f2100c0fd06ea080444f84de91bf27dc58288858bfe237a26fc65913e2279a100c3750402137a3f7c6f51dbe1fbc00a8029079615b226fc65913e21fcc3dd87a3100a0d0c4428ab70c0e14fc35485d7069a093c19c812d09bd2ade58d89bd8bfe377a442c4d5081e38642938afe84030dd407e8c65156e177c03687d1078a050409e85f304021934442856a840317cc632820106860cd41b480b119c622161018eba8fa3319427b85f3137a371c2b444df8cb21fd43ca87a3100a137c44282ef0a4e2c6c3e88b0e910b27dc5d48b050ce70d5c8a944df89aa35c4207852715f10dd607e88bf003e221444f89f10cb21fd43ca868b0e6e1e8c40287510cbe15041a184df0ce604b42208b1d06ea2852220c6590faa1dfc34587370686125458486970d3e19f425b84a908823542584ce530ad60bb46d3489f803e197c9728541068617cc27b8c65078e15ac2b480a1027a0f147958b4b03de227c2cc48858cb222144f88f8086eb0b5c1ba488598ca2adc0968885065635946b892ab1ef12ade2f9834318fd22163d187f50f9620143ca8f391ae22f9458e8b57142a16ac885467389be35c42938b1c89bf149c58542fd85f6193c7a484ea81fb03f47b385a30cb227c4131c7a30f9611fa07ec3430be613dc0508263028a03f437a86610ce60bf455b856f078a3b3417d42fd89ee0214461872903050bee8b88885066d098e17d8c65003e240433b866b0cea13dc2f980a106861bd455b856f078a098c584864f1d9a137c17e4b09868645c4162836901b6066c09442fb98ca007c27b85f301423d9c2e185a3068604b4584864d05f608542b783c503623b32584c5df0cb22c243d187f50f961e5469b8d71181a277269bc6590fe61eec3fa87950f461f2c6b88f730bfe3d82584c6590f461f2c58489cb0bfe0b6430f4b098fe61eec3d187cb1a6e17fc7b08b089ecf007c7b389f10b8619647c04f67803e0b8c2e188bf0cb2240433a86771ece3e0c2f589d713ca131416c904a9f07170c7c0c7a3100a3de62938c270d4d3d9e06b82e3161627fc5de82d70c0241426f8c6591ecd22fe00f88bf0d6224047bc8df11efb19644f34f799be219647b38a1c9a3f1ecc3e4437585de10d41ba8303040606b4079856b0d3e060245fc8bf1be219644f38d1e91531bd44544f6f9be2007c2d185c30bfe1e8c3e588051c322c8c50d8f6185a6187a68fc8bf1be219645928b9b8f46201429348bf803e196445f8b9b1a3b177c4f34c7f98fe0f1c1e280af01620da41314b9b943a24ac59282d7078e17ac2d185c30f462fbc3e586010c3d0f1e27b85f3068631fc1e380a11a3d274616a82d913a12db616992ee917f007c1a1812d028a22fc35889011be22db435886590f46201418a85ff0d520d348c54b6d8cb2347245fc145025a196445f8df10fea1e547b08b6d0cb21a2c39b87a30e762e6c58b82ef06ae) (ReplayFast.packedGroup 6 0x2a4450589b30922282c1168a928f171e2c2594a0b8686042450f8b031b8e13046f08a0b0caa17bc6ea4de18212371c5818a1f0686222c2f086551bab083c92a87d50fea0d348c78795066e0c040968dcb8c5e135a6e3cb030212007c5848da299ef44343f187e12552444467b84d69b4f093c3de83ac892314f42f0849096070424581822d03c12c0e0848655160626dc2f78c7c960717846ce8108943f04245118b03143e369c6f28a149b4f287c2f08d9d8caa31f2581ca89143e026e04d8d0e944704241a1814514460cda206c53d0819288e00f8b09069a495a50fc4c1098e2e62445c4c1098e27d214ec20f05de0a72248c5b91c250426116801f0212288c5dd8bf50bca195c3d188051a1e2fd2084c22d1b2a042450f8eed152504261168d951116195408489b9144e14f4248864f1696285c24a8c7e892308b41a18491142e1254581812d1ae232943c84b03866e0d3417786cda2ce1aaa248c343028a2d2c24886cc8213222c08482ed0c9e08b46ca86550ce608b432a8a9d0a7a2d2c545849516050426445822d1b2a19541a18d9d02122f9c3d187f3100a1e3467b8d708a330d3435541098a7a08b46ca86550212083c34587db0e6e1eb41778e11060904261168d950686054c28c812d021136766ca86550686051454a833693e714f40a2834322e2093c4f94d958bde17845134d379ae2348695586aa93e717fc68791e10bad222e11687f194ea280410788f91d751fbe6d18a7a8b5317bc32a87a30fe636743e587bb0c3e09b41d6454d8caa0bbc36092310a9a1f8418085510cc9042632a8a81151622344458a9d0fe2124c963853d0b521fbc3c883b7078204243bf87c713e6322a676c9ad09d523e62f785e113fd1fbe3f784d6845b23e4116801f175e23e4116801f143233b45f547c9a4661f22676c5e50cae1f548c789911519303e1ab85ff1be923e611688f91522287410785ef05de19549284ba58bc219542998d94940b17842db82d90512483247cc8f90a7a19541168ba50e7e28144d9473f84161cfa5d2c53d0bc22a0c5e082ef0caa44942498ba4940b303c502473f8bc21cfa66dc49b1ab61aaa66ac5e1238a2022607c49b18fd0a7614e843495f30bbc14e4a5b810a0a52361c0710d8526b627881450686108452d8ecc91f305142f083431696193c28cc33722e20d3412785188d9b1e8c40286ab224a0d3457c422d845a1ac432d801f06861b346078cdb0cb226b45f08bd319aa23e24d6c343003e08b43668cdb0cb61ac47be85dd1c3a26b266dc6b1136a2a5c2f28315039e0e3c537834d0cae495266ac5dd1c3a372a47cc7a3100a1aac1a687f30f1a1ac496388f9025a01bc8c982bb062a0e32652c2ef0f8d1b36116801f0caa1ac41a18b0924aa0d343664c91825a0602646c5b7253131fe1778b0298c3131490e4c0f845a1ac41a18145169619043278337069a0c5434084b725f12c0e8b38d0e8e7f17fc2db86a724a64832366c315231508b6116801f0d9a1cfc1548b03181e31845cd86591b822a5a630c2a9181a2982607ca85181b19645cd4b0396522bf46e08b1895f30bb419b4367881e0d9a39fc01f0d9a0aa440f873e952b0d3492a48f9a58e3b4435548c5900a377a39fc2a90caa1cfc58987a30f3a142c25f8af68d9b007c58486cc8e7f19544f345338caa1a2c39591050ba614ca366c6cd045a1cfc09688c5003e23e45e98f7d14f523e6963879510161fd435386590bfe2a5a462c01f17c23df454246cd8e7e04b411686cd103f19545cd46cd8caa1b343f9878d258e35c458146cd8d9a343c58e473f803e2c2400f873f103e19645cd89e71651207e54b85ff0d4e201446287a28e7f007c57c822d152a0d0c27b881f069a0cdc19c82ed049e0d5c32a873f139a273c47c89d69803083c55bc527233a10d254ac343103e0d3419b82ed06ae195451e8a45147623e629e8d0f0936459a40fc65524a91cfe107873e8a3317fc47c83ad8a7a175a133c20d117d08b6133814506862adc3278c010686051455b864f1dbe13c46f08337069a45c4127801d0922007c27484070a32107c116848d253e060407983ad0bbe303454a881f098a12e45a64c0d89e20514274840710952a5654a865919a6207e7578bb6875b1c741d6881e84cf05141a18b4b0c9e45c41338c018cc20bea133c4f1028a099c2744b4b89e205141a18cf509d619847a44b098bbe3ca2582c64f12712be62f08f2884f7083c600827b0e561ec252dc103010a061249cc4f1028a0d0c5e782fb038a24e452d4ab7828a0d0c6308cf5083e19842824a5b89d226be2238182918b195c53748bf886a489c90648a99e9a483209bc1370c4921fe1de85b5092a1eba43ac53f0bfa21be113857c8fdf3cb425944ff88ea13fa3e8cc73259a1752339c20f24a116a657c8d708ab727947918a56878f0ef470a42fd881e0efc0e08c0b0f0204b43e08e0922e102061df8080855326b46e540cb8d123b7c8b88025005212840fe40a199aa156a00fc2a901420514065801f10ea29cc17e83c70bfe168c2e18cdb14e2303c3e442a98142051406586570552007c54889b310fe0bf448083c70d62170c51f8673151d0aa632b80a1028a032c154801f110e26dc2f585a912020f1c3588f82855302840a280cb003e16a448086b103620f1c2d186770b8619d406b82a9098a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbec327849100e23cfc058855a8393007c1a18661039214ba2a8c4b70aa2007a1e3c01f0d5e0d0c27a86891a4e1c440e88533078e2c1431c455189ea19ca290c01f09ea0d0c34481451272060c89d843f0b3d12460a284ea86bf2cb41ab835e86cf0294051836886bf289c54e891d16590bf629e85d485af11dc361425f828a0d7c12f429d857e0da2040c08116123672116c35706e1023e1df888a8103020414e8d950c760bb432a801f09ea0d0c344822d0bf21a94359808f0fe20d9c16b84951c2a0efc17e8b9686cf299c54e89b906ce2a2a047c01f0d66193c27a8343028a33d427584fb09f21484038842703063cfc00b80a5011d0b5e58f8a171e0a2472116cd950c760bb4327801f09ea0d0c34485a903ae1acc352860d0aa218e41168a2717ae083c2498491077a2da2116c01f03ae195427a83430a7a0b5c11686c10c621dec3ca84d7895203cc0c0812d09ad18e61a18145135e13aa2a8c01f240613d44828bbf0ab62eb411685508ab7193c2ad460d8caa29d454e8a810a7a124c36087a7108e29622d4cd9505da16a42e6860d088e14f45138b6d1659111e32a8447045a4492306c64f003e13d41a1814519ea13ac27d80711e7e02c44d645cd9402300458645a98caa291c53a8a9d150214f42ff84930c19111e5e384930fdd103632a8a8b153a08b417ec53d22490a762e6801f0c8627ec14e801f068613d43448d270bba111c20685a905fa2c741ab8f268ab705146764447961627fc6008a7285fb125417e440d94fe124c17e429d803e190c4fd801f068613d43448d270bba0bb414e84470c7214f432a840d1dda280c2ad84930e7d18e624a853d2491103629e865514ee293c24991e7108d0a7629e801f068613d43448d270bba0bb432a85a911be18e414e840d13961cfe65285ff100e377a14ec6550a7a237c31c873f0b6a0a7239fc20f117d18e65348a390bfe126c306d1671bbd173e2fe8abe853b14f459d849b053916a600f8447868613d43448d270c9e05142758447230915ee3d48c488ab7273c43f89c685fb195468b83bd0ab5032e82a8e4b047a4042040c0cb05521734040425f803e1acc0eb84f506863b7c8b88f45030600547bf8d230c1a0e52040c34304be15ec040822d0caa16a417e85ce8b531fd45c0457b84be27cc5eb84930b9d097e32a83431746097c3fa8bac84bf27cc5df40cb8196097a299c343027a198212fc25f06be365432a83430a662f5c3fa8be68a67097c6ca8533045a15ec5d187af16a515ee6ca865506861fd22a8c53d0caa31fc53a453386be0b5e39f8a1684f31e2c353425f9b2a19541a182d717ae2cb43fa8be71bde289c6ca801f09ea0d0c0a283371dbe45c41a6825f049e23e40e4818300e6224413c42d79b2a0d0c299857b05ae08b42ff8a0b141a154458a42d79b2a0d0c58f8a1705ae17fc545820f19aa1aa41a68335049e34941d64551974a345c2a885a88af7007c1a18145066e45c41a6824f058a23e427d859f080e23ec63a453394022c341058a1e83c313d41a181450c720cdc8b8918d09f213ec6a540cb803e15ec26880cb03ae078409e83c78d5e13d438884cd0a0e120429b41e1803e075c357834309ea1a24693818308a2133429b40cb8af62c2406583430caa078432a83c70fea2d420f0c7f51741032e584857b13da12541a187af0196197c2ff8a0b13b619540f08b9b1621032e4f684950f5e14f4268865b0686032c09685ff0fa2277457689db0a6616a42a88e148f5f0ef42da87ae93db0d0c4f6865f0bfe282c4fa81e1173d282e4ee86a7025a20146d3917093db134432d8343019604b42ff89dd13ea16a42da8b3a93bb126c6ad86a68af72c244f6835f1416197c4ee8b57178a2eac5f283bd0b6a0f7429d86011a261ed42bd49dd942a1cfc5018a1313ba124c2d28e64942b1cfc4fb4a0b803e27ee35784cd1a5d0d7e1a18145066e0d741af88f893db007c1a184f50d12349c49c8b090caa27b44fd8a1506ae359a4fdc01f0d120d0c27a8d27127227b432a87a3100a26f24f6cb1d0e7e273a47cc343179e007c0a28edf231a007405d841f09f2167a14ec6550539222e1de8b388fdf195457c8f108ce7074429b460d823a14da2e7cbbf1c422e5a040cbc701022e2a2e6c343003e13d434485f91a4d124632a87db0f5a345c3068bbe881b125474f422d892a3a6a0f0c5a50bfa16a2084c483090202ea00fc40d03c2007c084822d17da27b45d7440d83c2007c0848beb143217941168bed1b462a32084c1e1045a007c0848bf5081a13045e9440d803e08b40f0810917ea288454b82091b2d042600f8b0903c2007c248864f1696042420685cd05da19cc3f784930ca6443463b87e30fc21f5c88885ce8ce7368c53745cd942217942e644919446007c0f08109081a194c33985e51bfe12444fd467383c2007c5118109081a17346d1834314de29ec2498cf68b9b368c5424491940e28442498c770b9a332a206c9ed1a2907860f0840d1baa2a42206c40d0212078424889b283c307840848dc7098e29cc47c8eed13fd07860f081090bc2282c17686731116368a339c5e10caa19ca0f0c1090bc2195411681e118f908962a38224943f17fc5d247f589361fd492a8795069a32fc26b4a0b943e282c5818dd5943a083c2f78f3102112c0e50f840d821217842064a1f9416) (ReplayFast.packedGroup 6 0x133433e423f98fe36b46cf823f1b3536b612082491d6931fe7648c7f1b5918c622386308b6316c46d98dbf047a3bea6d9ce15047e36ca676cced1c1638246f98ced1c1638246fb4e0b99da0914123823b1c1537ce11f8df2843b0f3c014821c9cbf005401483ce9b5703dc6d58e2a9caf0d0c8c3801e9ca7124c25e84a89bdb03dc7154c9f993e149a47cc5f51bd902a605680a900e201b447c4e2180d601bc34b869b0541385612082491de1384e2fb912e9c23486c2cc4e0f80460fb26b3c5eb1acd38261208249048e3eba6ffc35924a937be037806d06820ce26f2c2e90531338e2f98ce29bc334b4616845c9bab00a401382fe96bf17cc2b442678bc2099a0a3c341028e09745af41478056051c79d4ad98d121a1c56c4dc7993216626d3d15508693676546820b13652b960248ae5079d365610682091431356e316830098eb197432d85c8887f10fc0678c74841f17bc1074d2b83ae14c2692d00d1eaa0c34842478b8e361e2a691c7b30e59344e1a7910906e2093c6e1420f841e3c92433cd1310cd345612e833a99ef0b240014cef8bea15aa48ec1a31239173e2d585ce99db33b47a38e0699db33b411e82391f9133b67dc82431ff906460c8818b1e6d087e349868f0536087a010c69f0d42060a00ec0290042007400a834316bd0e863f883a1013933862638ce099ab11f493e45718be615c2556c3591559332e1638268925f089c4974cbf88da0faa64fd2eb24dd323e2f58d2898ff08f475e4c7d805a01da63bc3470305052e268814a98eb11ac2444c67829e102a4f0c5eb0bce278262fc0a3016e1222624c2f50641173601480270b99304e2fa856898031abc29b4bfd844e267a308c5410b8615aa189c1f70586486a085c8d905b24bb2027c2c118c61842006c3130216013c0064bed859608ca058c33f09ce13ac23a83a101623cea5f2c65919950876024821c979f1a5c6294ab3892612f455943af8c96139c27583af1d31042e1878313032a042a5d2c34d0f9649a25d1c7b910112e061a2838c9257194c66848df8bfe237c1c882d11899065e25e892b221905de02a8f3b01ce00aa0a4c197029105d60bb8174969717dc1714b1587da00a411841b981ce06e2582cb050ea11dbe106876e866f05143278336961b4bac3d74b03828a015e1a183368077015c01d8b02960b1d0c0d84b03920a123c02b4915805e233a247c48f221906c61788320815f124c25840578362245448281e9016602bc28284cf00ae01548158f7125e60c343554af9825a4a4201ed15f00792afe6ef859f22fd2ace8bb8664925f0bd41a7830e925734443f149059cce48a449541e98076241425c892e806b00d40f445518112154217ec5e105f912462788490875b17841d645238d66148a474c5f711d12a662f092a4806f030c01b47118d5e1c4235fc0c10d7d1146278845093db17d44f647f58cb22a6222dc6890fe9116622d869f08b12ac616f82dd01752a8e0238c32950303dc9514a75877245f43c187eb1941293e0699282948f46449514a298bbe17a45cb4a2385460a8416e8268943f01fc5fe4a1580d601c422f4a0d80da01c427545338616395c2998e70941734b4616845680330d0c05480ab06d20062000c0c30001280e1a381d7189d280624a84aa93e7333c0cd81a1030510ae215809c93db1514108856a83ff07fc13449dd828604040c249cb9ffe08e471a49b9816e10a404e427784a209da4d7d2cb0bad22e620c88b90dd11bce17886f2935b1a6c0c34959a06e3afc7dd42619a56098249cd1b50305211e0388846923b06a419b46f386a60c8210fc419013a087c37944518286114247dc6a5257e060a47cc50509d1237e1a686b691b7410c76582731f9522fe024856891734794942826f026122460d091b491170094633487f8826060c0c3806d0fea038493c8047013a211e1d0802a8ed71dac55c84c9158d1dae263876a906b10ac2a183a10add1ae61628268843f087c35c42558ba609523fac029004a1a1c8da91e9016e1fc665a809c8fdf196446d47d188f20fb23d7c35306e51b0e21084568a670fc472f442789e2127c0a184271d3213aa213c4f10a66139c213814322c917c61ab86c28bab17c413e43558baa37e41aa8fb08f170824125476b89962aca39fc2090f1d010e02189588cc3069c09445d58cc2175216dc2b705b51b0e1ac8ab08d2b40247e982391c79198612182371c1918e641a8a69097e292a318ce41209e08f4806460d811248b22fcc659191d17567fa83551c45173617f83a48b530d64551459f8e7a201a2adc4f51a4d039607180e50ca107360e68cee888f111c7fa82411c45154627b85348a6713c42724525a42a199a290c22722fd120e16c92ee890301fc0c14451893e139a223c23f04923832206c653193d0f1e1ac8a2886bf1c6c881425f85b21f3a0f0c357147502c61ae8c128103020425b80b1003e13d435981d70a6214cc29b848109060d0c283814504be060c31d808508a21daa0e4c45d18be10748ab40b181622c2432a88b881632c2404083c7096e007c1a186890392078434b8695016244ec29285210c9e33d20f0c1c9003e13d41a186890aa223740f0864f0c76124421e86a483c3007c49c81e083930d7c29e8343039217341778446839319545408a8b081a0bb43fa40b1803e13d41a181450392)) (q (ReplayFast.packedGroup 6 0x114c7314c8194ae130c650495794e6320452285e91736195c4ab8531035a229a640cb9b03b614c44ab8a72973713cc5328a7312ae2e6c52281db0d46337454e831519ae0e5454d80d70806320266ec5bd0b29335e32f8d2e973713cc53285e914e6195c5cd4c5d8bee32da544c5eb0fa929d632e8fb492af12dc2668a57153a29d453f44538bba17ac3ba8453136d05364ab86890d0e05345198133151107d60fa855f18b9057607b815c99ab29540858a3499a740ec769826f20a132c62ff860117ed108627785f308420f1422f4c3d88e2123261dc53f0c0e15f2144c2d505112a6632a8657168115ee2f385ff0af62a623e4c7c90c39301e03391fc9697011c1e74ab39baa0ea246cc60111b22e8c2be49ad8b5a21d22b1c5630b891db632b8cd28ecb1d943b684b913b5042e1ab810a8aab08342aa491d8f9a22b63db886e8edb27643b2c4c5097e27d22aac6590fb61a2c3d687371ab615523b0c4c122191d762ff929c8e470d4c35546ada3821ab22c4c58917d90c863a192a91b960c82375c07304de2562371c3a922d51b560238c068c6711842778cb108b1183635992c0811b17fc1d6403f807e023221ec3a907d107e6319863d03f11096106843d060d0a262db85eb0c020a2421245958bd224aa2c6c6592265155e2dc8ab2888b0d240c0443da44e155a20bc5e923a50f9e34b86a107190f7e351838e87331acc1a38cfa870b3354699431d8bce169429d861d24ca154a180c2750cd20c02161c5df1ea50ace2fa856e85630834517422b868608aa114c357045108be25e822e84b30404680422f89260efc253422b99ea124448e8f4883f706a428241e78bee007a0d5c45f019e022a0d3c5f70c19045e2228f2e818b0d1c1c840b38d3226b204bc033019a0a046bb4033812e3a0401980d51d19025e6c88243047a025c73d81ef1cf9025e01980a51b2208f40fd405988d6079a019c0590daa3a3404b82cb1d2a016470a80330eba3a22019cd91006601641eb8e088067025c1658e95058639fc03382c91d0a0a9405c8059045602cc74581e71d0e0e6401940b39d2a39fc033839d006715cc23483851b2201341218e7b1d0634fc74383f300660f7c747923b022e48fc0ca8e76812f01643b28d9080b33a3474081a71cce3a4c04b846d016639f402c848d186e1b8c5a582e31b2230f411c8e7b05163a0c693831681670af42c7822e80b3399c04b846d187630f412a81ab1d2a069c02c8cd71cfe0acc61b86e3085e079417282bf07ce3a1421e844b1d163a1c23385d30736105c3b6872306b2096204bc0971cce30f461d8e8901663a340d58e95018a122461b82b11c1610bc2348d91057639fc1f3843d08963a2c74385d307e6105c66e83de85630e741cc8e8b03ce3a1a12ac489186e12340fcc5f722d9031618e8e8d01663a246c881f91d16079c74383f31d12399c0598e8d03f23a2c0f38e87073206ac74a8469012e364402683df2476165412a82e91d0a39e415d80c50561095612a8e8c83f33a247338e8d03563a5423480b3012e36441ce858d018a39e437583df0ec2492c17482e3057609ac73f81e503f11bae6c883f7091a14a4747458d80d2399c74681ab1d2a0adc74484691b2201342ca82e905c63a0c15d826b0b1a39fc37585d303ca22b218ed2131cf902ce74680b9016602b40d3831c98330c4c96282a087cf30f461d8c211d05025e7388e7d0ae60f9c04b8e950af23a246968e8d0dc6140423682e3186e14d21f3ce711cfa15cc7338e931c1e30641728e95017215e474483e70b8a34b474686e3186e17cc22f4e0f8ae6069c16e8e9f1d12016474884791c1e02ea74fce711cfa15cc2bc80d71d2939c62b984029ccf364412082471ce239f21c3c2bb1d5d0ac673f818f056106ae74f8d911cce3a047498387014a06aa74fce671d023a4c23881a70daa0b2c2c4822e87cb034c23883e4826b0e7c09a4e6788e230f461d80d50582122461b8e0b9d0603546128c210bee0b9261bc48909e61232063c0d5018d1d9615a8e088dab382c73e4595986e3a0a2c8c5910b2a19422c6ce85032a39dc0c781131cf1031e160928280670e6423483ef0ae60f7c3b286d50066219473c80c71cfa16347058e80818f00cc1cc846907de15cc1ef87650daa399c74080c700bd399e1f7803310ca4ae473c4865818a017a2c6ce7d04ab3a0c61b8e8502260c3473b41f9856609520d3c1a703f239f474881a91ccd069e73b81a71d210e1e11e8e7c83fb07f41344385818e36420fccd91014602d490d81ef1cf6090c74082e91b223a0c1218e81070a07e473c41fba43639f20fcce9f1d26364406280b7014602d461e8c3b056a486c1198e831cf6005401481fb03f215cc2c7858d0b12090c3288e891d2a3a0423480311d0e3a34612886507960e1c172911d09193a7e74f8d909d5f09fc1724e9fa5ce091c0f78e7a9d3706940864e71a58a39ea733c30d1d090b6e23382da8557063c15587688563019c158923e9ccb11c428b8504863b0c747484e158c323a4a705c23d1b2138261218e7a99fb33f40d84df9869201fc0c34df3a1b60fcc7344aab86ae0d645554aad86ae2ab26dfc35706b226ea6d9c35915511f7e05f87de9b5b00fc0824d9f808e04126cdc4bd169908ee11d8fd7201a08e4720423b9b36090411d8df89b373ec41238e0c98ff) (ReplayFast.packedGroup 6 0x1ada661c35706b22a7a64ac65523a10eb63d387bb075931160528c4498bf179c4334c47814a4502599c5e90bce2cca5b0cc47071d2ac6767909d0862422a527d1b518ed247621a9225040603cc6808dd711611ec61a487b08c27184c14d49159baa1b8a24fc1a11e85003e007849e81e3003c07841c9801e0722112c00f0449031e00780c6828f003c0a34905801e330a46ec00f1561235e0078a4e8163003c05841cd801e0732423c00f108d04260078108919f003c76648cd801e338a465c00f1a95228e0078d6a8dbb003c36e40bb801e02ea015c00f0055075600780b718be075243cc371049e0b4493948678bbe2d8242cc5f71ac51cae39593128f6317dc04482a08e571cac3d848538bce17e219bc343066e1242414c64f09211d8623e8504863b0efc18e408f968e023c5b145cf8686340a2bac91d0a31106e09c841a8aaf003c2ba8cf504ba127a209c33123e500ee0688878805f035464c400f90ce00bc18a802f001e00ea0f4c53f0b9d015617780f311f900be46e8055119a00bc42c88cf221a1f8c3be872f005e219c0ed86b30826228c64a89911052214c1a384f514ea235c117855719fe232a02ac86700aa241448a81e9099e00bc3b088590fc6124c3be84a901e6048c0e79030838703dc6f541bd844e16b403e4095838602540de400f899a003a73bc0f70849356e3d4872f1ab60e02700ce011eb122c61a48e7690cf219c4584e77811217dc15148f3869217d42ad48b1a5de22c2433c2d9116114ee2f68866807b17b429d803c801f015409481d1001d233646684c9098623ca466c8cf097a233231dc65f0d0112062ef85fd0c39074e0e984808403011c10042c5858a18ea73ac9ad1a3e187a738c67d0c7e15b26cec54503de15aa6cac9a3192a2ee20accd951b3900ce019815902ae3b9a019c03302aa3ac2000c15700011cae3958276852316dc1484e678d7a0272136c26d1d6539961e783cb0be64c2a70ac3f121d1383e03180691d4d382e1a083349c1312bc8344e01a18612bc8654df380a611a491e449f893e37ca6fcc1d109ea11126f9c49d005503c632580f08323041c0c681911eed372e0cd81dc9b5f309405c871a870b0e1404e4d9186de367c2b74d778082086a69fc65901ee36ba699c0a3016e1232697c33f066900c623480309a5b05f4381819e8e37035424646738d3e1a5c339424d8e36093265ac1a308ea46dc0138cb49a57190c326859899f702242fb8d82998f179c6634cd78bd21fca582c12d1609331e2db8554983b475c8fa492f869e30744974cc185b239d2582cb0506e532960d68c9e86cb1a8c34d846d06c932862ef814c9923179c8d14c7d8bfe177c8e9401b84064c2a007c00f003631f20aec13301ee057237cc0490df107b61ac81ec98fb04140934c49a2f6367a078c0f10449291e1a78c488f5f06d43d74a398cae196451c45e185e208342f042538bbe2dca061c0c304a50576523815c92cb25940a64c119592316c4b14c0184d20a625cdc1550f5d0c168eb83048c77190c31d86490c9e07f254ec0e91d352a6e1ac86aa952f12ec3ff4a238352399213bc5e504ed087e344821e884f00942134a1f868e287a2f7c6890bdd02062a580808003064c0004637847a40ca21ec637087922e63588cd68d6f1acc35b41f989e607e2454d205117111de0358cc0804711dc0974011804600420cfc19f23b507c631e864501ae167423d868722ea49f404e41bb83e206ea43fc345144517862f088a8884f004c21345ef8d2621fa281c659194909ee2f7827a85b717bc281401980a20b6a008c01100311b0e27786c28dbf150c36f4a918e3a4a9c22e4a7f8ca619645454a7384de31f2130c33101460294448826101c237e2163c2c7190529965328df307ee0fbc72a4a65a1d243441fe8e5c887b18fc32686450879295e164823290cf0efc26388668da706d43694887803e172e2fb8e1c829b172c0a68a9114fe295c26088871539295e0a68a91110e2a747a09180910f29fc4438a56948b18048e94a338ca61e8a132c65f18aa4b8c132930a936f451423780a30a09221e0a68a91062a221c40592f7153649842e18a9718c229ca443c14d152212fc3ff474f836a327a28cc5e90c39053628c814d153a27ec2e5c483148914663a7814d153a197c53f8a9b25ee180440387b714ae0f74700445383a213d42668c0083931acc27a834718220e620a6c5bd0ca6199c42787e3069a2e6c5198353148a1acc0a681d7018a33441a381d709ea146444385dd0bd617a422989b714ca1a1c16e80890392172c0c1414d8ca6053422987a29737213c5cd83571489135e24a84d6990303cc6484b9b8ca61a242298cd08a3314643578a9d14ae29cc2648ca10fda1d6428c86b3148a255e16c822c88a717a422984f314c91ade27a8d2a8a3329fc28c8a450e9e2e6c35b8957153a133429881ad05b204da4abc519148a1adc3a78c810fd21b1c663474f8b7e295a35bc519148a0d5c35b86150c3637d235bcb9b0a3229141ab86b7153a133429881ad24de20043a746b78a3229141ab8c810d6e1fb430b8759045914664ab8a651736076c2988a73096e133452b8a9d0b7632843f187e90fc21b1c8888d2d023a146469786250bd633ec68089b69a5f0b4416a8391068a26da28ccca10fc2444428c4d2d99f614641cc4cfb829a))) (q (q (ReplayFast.packedGroup 6 0x23e1dd808e943b40bc739823d20f11ece3d987f2943317ac50c49a38bda1a2a4a4c3571b6524e61ab8b16922324448fa436586ca0faa20ec949127210724a4d0b71c8a0fdc85d46618cc20dda49cc3fd07de391a489c35906ae2a82476c1dd190d22a66c9845e907b0434090481d817235ca3eec5ff18451f6e343881c8e370d641ab8aa487eb1f6c1fa871b21bd1f6e87b8e1521b51c6e1f790ec87770eec38d8bba8b530d5c2d4471b87720ef45c943bb87760ef45ba45538d0e39f220ece4b07e643021d8c41d07610e8634886870d1e02741d085528ddb07ac38d45d58316063420591d90dd914de27b844d1a6624e2299c5370a620354237848888370af4001407580ea17521fdc23920490c9e3ed841b08020fec72a430b8a660c2c3ee83268fb7106c86f83fd1cd91f2601383ce8ec30ef41ba441ba1b639a41ff90f68823106c208463b8d6218ea188cda906211bce3cc921f072108762b3821c8d8b037c1c7455388c210a22a6d2711a66472c246453b8752459437144d7859a49da260c8a907190c9e1858326891717fc3e4440da1264a5c71d43c1a15242742e9903886230c4484643b78b8649821dad26d0ec10ebe069848a86570cac5a88b4509722d72195c32b122612ec5e6432b907a2eca188ce3d07e6425217cc3bd014225da116d0a71c760ffc845420f8cae1f6c3d683bd0aa618ac68b400b872a0e3c00582bf1885071e34384f114e9065e0a1802a81031bcc5cd92a2801348a40a685bd1b4e0824914814d05de16f400488fd010203d64a480f713fd0206914814d0012083c04085bd05f20ebc33387e30fc21cbc39c8eb50b7a199c3f687590fc21ce488887e325520bbc47e80f31b4e080c2f984f503a2395c1a18db50302296c0968141120a24ac2b78d6506560ecc24a8c7306ae377c188822d032e446407a806906e60ab40e343afa432275a17cc5bd0012394a107c20f245200240a685bd0cce1f8c39787e10e723ad44c889d6841f48a4004814d0b7a199c3f1872f003e26441da408185f216f433387e30e5e0024914814d0102083c4d18c5b1771083e2de86670fc61cbc107894918b627fa040c3af0b7a199c3f1872f0fca3afc329808105521f521daca1d129237144ff43af8b7a199c3f1872f0fc21ce475a42f9a4522ca4914800913ae16f4107814c85ef01bc03591ce801348a40a680090b7a199c3f087390fc61cbc1ab86c480ab18ac2554009801248a44b8814d05de16f48fc88fc801348a42de80550cce1f8c3f6872f0eb2002448e814c845f179c5f54009a452337400480550b7a199c3f1872f1a9637e43a1812d148e2b140a28b8925521df427a81d106922dfc5b984bd09ad00269148055076a002411782f7171d08be2f4822e85ef17d42de86670fc61cbc6a587ed0eb21fac3d0877d0e860d24263814d1b4e080c68982f905ee2b4c7578bc485ef124c17b8fb2845f0ed49149201179a12f420640fb89e205141d74009876a16f433387e30efa054c9148653045e23bc5c88b7f16f223b42498fb307820edc206854f0a9a03ec00487d6881b368c0a6422f876a16f433387e30efa48a4117853b17a60d44206422f979a08bc5f543b580aa48a45d98ba10982094c1da4055a45216f45898be5164a074467080551a0133869148b130b7a2c0458584bd0cca1f8c3be8e3115ed2f962de84c123010be6263849519c20bde5f283b30a7215ba004c2f905ee0022746c34f234d394e4f8892a81f71df432984931ca61f5c17c80fa9a073a346814ecb8bbe1e8a02ac05502993b262ef892a9d6b16f436289911d693afe4c88a208d8717cc1e286c29d7b159c31046c5886a1b1411b882c939b0b544e64e0f916200ec3d84d4d854235341514def847a410a5afc621108e069a539c20d041626a2506c601215d075605a81d48aaf491c2ab41d3868a074a05fc0bf14e516be2ef85ae919b150c46644138342104a2e7c4f10b9d109e01384268bdf1a442f745438a862d7a196c0651c1d0b1619682c4816328340584c7f8d5e31fa132c5c304c91bae16886ea8557032415541779e6a05da2d7c5af1255051e6f781469d6b0d3c4e24d83802e021c0238d82874b0e9496c4eb389da13cc5c44eb183ae13d450180e118ed39fe73f928c9d5f32ec6da4ea78b3e20fa74fc6970d360a6a175c1a9001504a614682ea81bf04a406f8e9a8a9b12f4249854c9d2b076c0954e9394f6394c53740df8256037c0944d2b8c9e190c0018d2a9ad70bbc6f646738cc635aa021c6a103a219cc0218c4e90c70cfc4314e918bbe17ac4f24e8f8e5a1ce48bf4e8d898613245ce4225844a1662745c11b023a0e3a744c34914e92d7e1e28b5e84a717a41294e87808201140c34e858a824b8c1cf8a2493df17ac2f489ee9d0713d435991889d0317d48b64b958bbe17a45ca4e7f814a02e42454c3d9a7a30f273cce7901392de62638b7883bb029c05b81dc9ba3178c2078dd09cfb13b435242198052005c10c4e7b97a22fa46458bb68e070d1c3814b2781462c9a73cc1df115126861cf89a09baf0a6c6bb829e9b3706a405d47538f1e1d4c95b4305892603dc18284a891a70bbc46945198bfe14626b5c29118be24aa6a5c0f3244a0532681cd9b168133fe279853699eb0d24671c08909ee060a062c6b303ae031235bc5e7125507260eb92030392) (ReplayFast.packedGroup 6 0x78e1018a1e81fb16b416a82270f162642025c25f04ee0b744ed804b16a2007c0f1404b89ea092c57681d713b61ac41a380fd169e18040258b4d0cb22d4429f8251156a24045988dd1169236d40798d2284a30bc41288c8106490b7613b825f01fa2d3c300804b169a0b74479868901ae2ad41ac8c6c85bb092c57682770d62012c5a6825f038e2d2407e8b4f0c02197427e82dd166237045a842dd8d62384c06b8d8c84ef03f45a78b530b5e2d4212fcb3b12ea03f45a780f71a462d42128c5e504a226bc951424b96a2177c07e8b4f0bfa19642d6825e8097083407e8b4f044e012a07ec0fd169a331c52641e3956a0b5413b40fd81fa276c2f58df1149903f60f185c316a6482c3f1872f01fa080c21a8a4c81fb078c2e18b5324161fb43ac87e30e5e17d407e800f149a2cec62d8975123a22c40448aed05ba2b342c9922c83c717d42a080fd19de15a44f68203149a483c5a9865f03c63a12110c62d070103f65a88a4d1ce603f416882d513b608841338b4c844308845a985410bbe293433387e30efa234c00782b311620ecc59d8dab12e908862fa85410cbe31542e18e4f18a6166415a80b9158103f67398b510bbe293411085ff01fa187c5a987cb0cbe1ea46158b4d0a824aca110ce730cd22bb4526822106260bbc5a885df0bfe03f439f861f16a60d341ac87cb0f9a2ad43d4872f0e3234bc6158991049619345a689db0406393a739c66915da168c2de86f516a51cfe753830e8cd32d442ef82d9149a196475c40fd8bbe16f407e4277841209dc334873e982b0d9c60a4e5785b20b544e940818eb21cdc3a580809ca7084c108802a94e729cc520820913a5393e2e18cee9c4301ac038845c86170c9c616830a8ea70b643a946258b7e189270ac3630139245648a916a9bab19746ea4d23935a348c9124d7b8b0e35ea704c35715f937ee83a8e091e9d0a3e14782e29bf337e47ee90590486393a6fccdf91c4a091c7df49cd85b227326fcc245049237ea631c0b918c537963448363013a101c1e1886f0e3d0a66189840305311f2600987c89bbf0afc7054dd58be6446a6e1c69922b10abe02882ae9b6713f406b82f32165333e66792c3053d36a62e1867e9b27309493941ab83561212157c1e5055e301a01dc2a100760a8a12cc54304b20f8a019c0331eea00cc7548ee487c727b4015821311990ec61f183b08a8b17d42a282110add36468d091f49ae71a1c277885899bf03dc3ba46b781ee337c35b41e98b5607a268fc5eb0b5a180468f4d6da3760fa26a5c5eb1a3f456c26f4d138cae196452549378a1624dc97b442d8c0210b267dca971015210e262884299c3177c2f589d699bb13dc2f988fa994713dc3724c9d8cae1964537470380e61c0a626c9a701ee2efa094c5ff02510be610682f89887345c3158c949847354464e9254915322a42424a5b8d2e1a841ca403d8caa00f238ac49309761c52107c5e7041d12061a381cf14b507a60f484809523180444d445f8e3a2a4422f41e99a3e07a21efc69907bd300e2ff814c9243097400e406f80da01bc0358021054106c639787430361021627b808512412f4e8218fcb048638d25e6c11f023a3402552cf1915490a5627b8347052a31dc0808890978b35b48da4bbba3de0e3a5cec44b089a17bc7414a5b8206296a5cdc029180506c69518c81036107560d181d4972710d40a646b7826635c21e7c6550bce1f52043c087079d16ce2d986b6860b0bbc18249c18caa27025bfc8d3143d2dbe07b8b9c95f308dc8bf4ad58bce17a453048df8bd2200a209c5df11bd09861308412958f08346d34a1f8b7a287a527ca8116dd287e0078351125509f616a827c93933274286498394ae33b242acdd51ba51f6e1a387da838f0d240e348358bd617a44e4443d887a46f42b74379813a0de4269482d81ca36422ebc835013907060eb84f51d62293a007c00f130600245c985f50cba2dfc41a920b0fc21ce44168e830382094e331858483832e4c0e082b30a8214e42de86650fd21ee43f187bd0bea260c1a4885504a6175c3ee824f1b86313242ac5bd0cca1f8c3298b7f05de2e4c0e082b30a721f5c2a0800f092a33745c485af170d07060e08253193507061d9800f0b7a19943f1877d1f66070466e8b76905b02741a6882d09a649ac9088418888b2b540e08ac6801f2e4c4c18b7f0b7a198c27886670fc61cbc3a18b9b0012003c0e788550ed64a8c0798af9088921565bf85bd13062e4c27880090cc6003c0e786670fc61d0c42a80f3088a04b49488c9b013617a4562400f89e217d450f8349038e38840a28d611eb6080400780b09737260c27886870bea19748b68008972727c464d481981ee206433249838b7a260c129892a930716f433387e30e5e2dfc62d8c9b0bbe17a44c14b8f8ca61f525bfd2290299088e111814c96f33f4c71e8243209521be38d8cc307ba2ab20ccc6a3054504ae0958127033204322ebc7dd04a6175c4378bbc96e717a48d145538d66154a569c4c90381272e4e58fca89c7309427181a6875b01bc035809f01563792094c3ad2625010602081288fa70bd43e9440f881e0efa305c237061d03c632680f0877f3a5c305403d877e00f2552cca317652a865eb8bf109722efa523c23319d926ee16c82d51375286627b8cfa841f16d410747f98bce28621ddc5df0ff1)) (q (ReplayFast.packedGroup 6 0x34c7c880bd02864b5436c8355027f012401686370ace04fc10c826b00f610bc10f414381a63e440c5818d1ef634e479e413f879a2d2c21783831de504c632a88a4825f0d5c3008df4824f197465140ef85aa082c2db872a81db035c85a40c9830a093c64240c7869e0e02061c67b20cd02b61068ab681273d6c2a240718b32167423d812e8073197c33e402f89764132002c6450bea00142b480711cf210e409d40058d221a1c344806d085e09ac0178831000a084413f8567050e1ae4665853518f2101c8ba871f24721bec63384190dd20dac23480391246030a002c6930c92191431e86470bea09cc1e28071054600140ef4071889a04ea017c64511d21a4c343806d0bea00bc15080930a36045c0ef402f8d261a4434386450c7a01b42fa8567142a01c4056829f0a6a1184566917508d603541b586fd017600bc6338131057e1bdc2d083c30af20c6c92140ad8d0e06fc036826b027647c48f1809d18ce04c420c86f102a24a3c0c580c906d61af42e98467055e1bda038c0b700e2009c3f881a9012101c62fa86910ace28540008e5280db19741a48089006201c46808ce301c201b42e58e13038e3374448845b016a02dc1d082691b2501b60388d010692338c070803101da1ec4939821304222d7c6d780310d1a03b493987b118c60d240388ce300da4ac41098d0101c208445af802f015a241472983c50aa2022421080c722ea16842a188f30b8d03b6056868d00e234041a48ce301c201b4044865d01da394c1e284210aa2374c1998caf1a8d03b60388d010692338c070806d006222c40768c65120a0acc1e2802b04ba03ba076c8b105760d240388ce3015a1a34018865d028a138c0fe40ad80e234041a48ce301c201b4018863f11d202b407688cd056619ac1e2802b04ba07dc63780090be20c5c4e540efa56246d2076c0ad00e234041a48ce301c201b40448e53078a10842a880ed195e46d2076c0711a020d2467180e100da394c2a1866b011210840568031027a0b7435a40ad8c7e23a432180711a020d2467180e100da00c404487b124e6084472992b116be10846128ddf236901c6018808909ee0d242fa81c501da230c310922d1c420f1405681851c1e08447298141028601c46a480b9255e49ca056c5f501da18841e284f71c42040405640ed83a203bc018813f032e04fc0e880ef13da03b41f140ef89ee4912076c13f034e0714018808909ee0d242fa865d02020614073814101de050c0768d4d199e286489a809d0ac2328c32881670cda049a0d3c13f034e059e0e884f7248a00c404483490bea04640c28e0f1ca6059c0a08c871b5e02e40ff9272834f04fc0d381d109ee4914044834907c604040c280e7099e049a0d3c03103a213dc922813f032f383c0b3c08909ee0d242b38e5313ba286209fc1d10a860f142a8846b0062321c75e8e0e815b00c47298e0e8063073c0184071978a10840cb4031827e01c4680834919c6038472980ad0ace18842a8846b011213dc2fa865d00620c546b186b1034e1302018c089027e01c4680834919c603847298421015a159c32e85f50aa20e9c1a48ce31a020384310846b09ee171c2b981a724e6008c12c8e8304aa059c05e8261040e0c4c5e68585143a43c4737803121c509663448caf236d069e16f800104a904fe03884f70cba02241a485f50f6222c40e78d0119c6038424089050ade0f142f7802b1d062164610825d027e46d429b8caf245904fe09f84cf06ed02b612c807180e2027c0569203091a069a12cc1cf04b10f96079837a87030e0407992a30e5a1cbc931875110f22fe21c0c4f701120d246808185035a2c12190c13306410dee32b8db085af2d9c5fb85bf059509f62f5827c80ab1e0c02a427d93220824399817f04f90b2e2ef8388857310e41e442738cba15bc3478650843f159c1e441f18bbe17a459b41cb88de366a0c9c655193900667ec905104e63b4a00bce87042900062698019002e1a1c34480270052064c0e580d703e2135c665926d1a7a161c1e1809d026246dc16b86fd108e102c16086fb027610641f7843f0e021ba41f280010de1072e0c98019002e1a1c322863d004e00a410f81df0e4245d4423871f0b421bec1f881ca843f064c37b836b056e014400c86890052106415c809d02a20d8c35c837b08ce04c410f86f124be07942e991bb0baa09ac60342b986d61a1c322863d002e009c014840722ea211c38f85a10df618640e5c3ef0dce1ff43804193802e1a1c013802925a21e6490f921b0262106415c83c3013a02d405c82cb2446101c42391b708520dac38f813b0df6102c217805308d210fc0c9909f0dd1006634986870d1a1a241cb802700520e0400c92d1046216243cc921f2436163c09885d10ae60dac20c8e67078602d437e80672446330c8db813b1be61bcc20591371999006626986930d0e1a3434486f70032135c9368d3d0786027416b8cc305820e4408981ca80331bdc26986870c8a18f4344802700520dac17985a107aa0e9c38f809d03be0d8c35c889106f63a6c20c813124b200621c0c6450c7a1b9c1c081f106d6166417943818f32486c20c82cb0c320daa192c65f0d050c3e2f584de85bb096c12e8c6502122d7a13bc65f1b51097e187859f0d5509462a085c30cbe289415a80b9059645ac62a424b961a1c8a025c04b1499) (q (ReplayFast.packedGroup 6 0x1ac41bdc31504ed0d3e1bb8a8d0b860d3a1bbca7902ce29442da871486bf0d7c51f436b85b2303c0a6430f8bc647b217cc36b15260d7c51f830f0cbe0be42d1844285f3300c4d982d5029a179417c430f951e16b4601814d136626b43db87cd061d0d7e601835e86d726cc2de814d0bca24aa1afc167029a177c73188c4869f26b454742f98c3e1f2c731816685bb1ac48c542b18bea0a82126cc63182d00c616a8209049a30c200dc01b15b60b741588ae080372aa416c8a2f00622b8400d812f15b90b7651785b9158d087e0b382f91572087c570876b0b7628bc40c89611b4617a42f58ac300da270a10fc21f00360be210fc21f02ce2ae41a78aa9145e0b7456780f30976124c430435d8bd218921a7c2d915ba0d3c10f8a2f06be10d21a7c5bf1571087e55c85bf145e087c10182f9069e2b742a082091386393c036800f15c10d3e517821f02ce195c17c8209138601b456185e91489087e51781671572087c25d8ace843f059c4b080f704060dac101896106ba2b8417c816701ee0ddc1bd8611043e3c2433d8add05f22ae456783dd087a3c5a10fc2f90c222b7455c821f07060d3c7834383957219ec1a78f1687033c2433d8f1a86f70be42fa820913850dde101896106ba2b8417c83770a82170c985856d0be631221bbc16712c203dc56e8d2315bd0dae0b382f915720dac1d983b90ae22b0a1b5c16705de38121aec1670ed616f440c8a2e862f388c33d8e3285f32b6c17c85b315c10be61ae865b062e0be418a86410c8618fc89f874c86bb0ac456d434f87ba2b3a158c2b1069d00c6004920b0fc61df4397899113861dcc55c81670ed6316c4b081cf00622b0c2f483b9095a111421b80f30e050ac656f85ff00362b6c5548adf0562281200dc5c300350d3e56e8a2f06370bbc3b7401b8cbe006c18bc2f91a69006e5548949003612dc0b38ab9062e083c56d431782ce195c2a08d67145e270c47c8ab68037197c33e8697145e330455b801b15b50be65678167092628bc25b82dd01e6379a16ec31505ba2b3c55c8167145e0be456e82fd94ae06ea16ecacf15720c540b38a2f05ba0be6358827724c22b6c2d185e705f10b7616e8a2f02ce0c5456e8227017a100c11982070172118c0e78f0b01ee258216ec31511722b741138a2f017a100c1198a57040e02e40e7819d12c23c2c163c0f702cd0abe2bd814c855b300c97a40398b8600e2155c4f318b90a9e30e91d30f9a189c456428b8626472414d428781ee0dea142c3b9009509fe45f856a84df087c8dd8c2c84c30a2c0028a74843f30b428083ab0add08668288fd90486390a108cdef1c6907fe70c8ba3187502360a285ff011a0bf41278407105245c20fbccfb0a4d07ce32e8e8083bf0cfc12d835d067106fe2f986870cba01b400f8e83001106ee11380bc83733bbc77c82391b79069e0048b090bce0d1468181a709ee02240e78187221a03cc3f1890f0efa3a4a0d3c5e71a0632842ef85e71b29032627b8349011203243d8418b954a2a820b3ca6d05de062c5d881670ede2eba0c5c18b1765067e2fa819798a61844132804923bd062e59f85bf032e062c536865f04ce2ebc2e184430315065e0cb8baf02cf059c4fc85f503162ecc2ef8a6d0cb21e8c3ea87b5231e26b421a8bb1040618420cbcb0706ae2c1c6608a6c831b177c3e7413382664a420c5c18b19362ed20c5c5df1765059e536815b8bd637c20a8c5fd05b239d20a1cee91dfe090c6db413f8d421a5c5b08a5a827326b458e40bf814a0b046e340bd817a02fc7c8413586621ae2073c1f305fd02f607381ad0179039e80380350a2e402a05fc035200e147c80540bd8cc2402a051c2ef1d1e489201ad00b200e00d48a2409f8ace0d5202fc0e9021900d601a9006806f159c5724035817a339c67480d5019e034c7fa8eb71f223834031802d009a027c80780350486017c7d880a301ce18dc40880372006499c09f856703761b647f982b9054e401423292d4806f027c80780d51fea38346bd8636806b027c8078e0d01a63e440678eb701aa3fd405e86d10db202fc01a8ef3006e402a03dc26b00f500de70680e7201200b428b81352006499c1fc8047201a1214217803700f63ec4135826f0ace0a147f9413597fe40046bd83ff2019039e1fe840107ee400480681352005028e051900b20120ff41fb900117fe400a05fc0d51fea033c75b8e0d013e403c36886d9017e339431885a3082d02fe3ef803704d609bc0738fb0806b1b4436c815b006a1afc05f8fb104d6039e1638ff28147063c8058a231ffd027e70680cf1d6e00b405e81430146499c02f80a3200611a480580d51fea0ab4706804d019e3adc03180d31f2202f4367809f0ed2062c7bd40a381ce40248058143200203547fa80cf1d6e029c051916b0ec61c741cb84d1200a119c218841502721b8416a8c5081cf402c05e80d5019e3adc0698f9102864004706802d07fa21941aa86d10db23fd4052809f1ef6055c05f80771fe609ac641409f8da21b643678143200203547fa82ad1c1a01340678eb7005a018c0698f91017a027c15587691ffe063479e80e702a210c480284e10372067c0a980bf06623fca0a8c07b00f209bc0a98d891fe5027e05180a5013e11a42339003200a14ac270810922dd050e953900308d203547fa82ad1c1a01340678eb700c6) (ReplayFast.packedGroup 6 0xd640688abc8257247c5a141078d62452431d8031006a168c340863f0c86041c09583c317a904ae1a6835915a2034619f8d2f071a0e3c15d80d105ca0e1c159410781be12fc07ad0a3136e42aa03ec4bf25f100d601a8cc700f900d603e80df003218ec4858e7a806300d406f807d0d6245242d1863b237a17142b380f516b600c450d40f58d62452431d85c50c7646f401a807d003203d41bb89e281eb1ac48a48567006a0ecc03e86590b4618ec07a8a0900630bbc10480311f9e0fdc7e940f5897e0dd440185eb13f900d61a280df0d621a0431e863b0cb607a408380f502564b646b98e1309fa367c1ed803482571ac43fd81cf0d8903d608380f50c1204aa07ac0df003235cc07a41078d6245241a2863b03d2037c00c8567020e07e46b984fd037107e68bd812a820f041c27e8034820f1ac40e38d73189100d601a8fd5047238fa07ac4fd1e15037e03e80190c761ac4340865b01be17742f485eb020e03d45be89ef068a2cd42a984bb08562e1a083cb7103f227f207ac1db09e60eaa06fc07d00323a7203ac2d500e901f603e863b14e101f631d8a7d003218ec358807d058612e4645891f0efa0d341ac879d1462143419f8c7a80fb1ac40ed83a70c761ac48a485a307be370c279834d05a22e5460186ac8033006431d80df14aa0064079863b01be29c403e84bb09263a541618c03020d037e07a865900fa0064358863b073a0ed40b38b7101be261c2f4803f233e2b2c92a81ad10c50ed607b839d01ea196403e80190c76037c16389810bd23d8a1cec0f31d2903d600c86b10c76037c07a82c709e6076c1d340f58a1203d2163c2c7133d03d607980df00fa006431d80f501ee124c25c81070bfe269207ac63b003201f406f842f130e092c07a8aca85fb12fc2f3880281eb18ec00c807d198e2edc2f98b4304c212fc277858a80fb006431d8b9f0c76006453e80f701be263a00cc2fd00fa1ac43408643229218ec0a981bb0b1208d452b83d70462100c0f48d2f002a081c1a283d901ea181c843801906b226fa07ac14d12ca03d41ac88da85fb01f4358863b22920bf40dd8589046a295c118840303d20054103834507b225044c4860719a50bf6358863b068e09e60dd81e994ae100c1c6412583d2053203ec07d0c76076c1d582fd07bd01f603e82c30c7224da03ec0f700fa012c09284c501be262a092c6b12292089c05e85891419041e08386a680fb124c079860100fa0b0c25c92f7020f09e440581070f4232ec092407d8d62452431d80f701be168c358839d044e03f403e80bd128a0d342018b80873b12e449b40df868e0b740e780de800300043f8425f84be12f426192291689097e2de825f1d922e8212fc4c9009506ce1048a06835f0b5416c89d682af090c7e74155a5f638ea029c2ef156e0d5c977823704bd00fe12585e91bfe092c21785e9007e18143018509076a055427e848709a2055c0d981af00a607ec1ac8d3a80a711d423c8d6f1aba01a4029839d0821055e287879b22222a6a0aac24b085e14242428d78807f1424353889b2306202440586c70f42188c287803f049230ba01fc153090e2c9c6c0847d0a0a068c653815502ae31c401f8c58876b17fc44d8461090e0ed46c044619b1639fc6bc444d8caa179c44d85ff0707331c0a6432197ea0eec3fa89e68497092c1ac92f90d5620343ac880506422f9425c84bf0f5e2bac5258b3d168e3a946b985eb13b1092e226824b070511362268a49198e0d7a226c4bf0a161e7439789c1149e2982222c4bf10050e0e226815307062ba425f8ddb16010e0e1c18444889b2f9459c84bf0a161e743978a6715022dd2222c445089a2cd497b88050e5e29245408b2e889b111422184bf0a161e743978a6315022dc2222c98112e6110e25f8936887f0d2434f8e60887b163c1eb44258a862e6a0a8c5df0b5a054202ac0f7041a0c1c21280550e6910de1ac86a8883b1c6c20e804a88631f5439e834f1d7102ce27a8e8880771a5c01d80b288573074912441989ee060469c812084b31a1c12c43b18a8e0ec214cc3d70531105e1dc837481c7038c1b7440b8a82393a130c6891b9d01be1a4806e802f18d40a7868f0d261a44346845b002e0a3447d81a10d0e4aec10d826113710f8e2d68574879b17ac65543c38bbe122a10ec04904390eae35783a7899a198429841c9862a13340e443998d9a20142a78d1085bb0c5416e43978d0e0004215424b836a092a1bbc6591512082460f435f94a60bbc1af89791682219c6f6435f86be2d642418af30ce62d8c1bb834d062a0e621bbcb4106be2d6427a848315e6075c1a38a530d56201439792a903622aec7638db503022d540968d7086bf294c54c835f15762a6c402872f0e86489421a80f304061e8c4f080c916650d7e284848315e619cc5b186b10cb6221c599837706be2d021bbca9910050d7e25c804a869f0bbc57c8eba85f30d5c59142c3829a0b0c9148a9285870be41bb8a8d0bea0b0c0cb8a8f0bfa0d3c1bb8a8d05f20b0c04982270b5a08c41cb434f8586297c0b3834f14a21ed41dc877d22fa29e2161c1670cae0d7c1bb8a8d05f235cc5418495074e168c2e1834f151e1ed429f85fd044e1f4c3de87d7043e0b0c176824f1a5e0d3446c43a785f20ddc54689ed06be29442df8383151e08c42fe83a1844e0e5e06b90348707))))) (q (q (q (ReplayFast.packedGroup 6 0x232201dc65719ad00be011802f007502161ab806500d2348426c403b8076007c0328085111e4a4495a8a9a810b00ec06a8085066d0356032806706c902161a9806500ce0c8c3a3817f00c60f32030c5db0c4e1a2a01dc27b00c601a401d80851dc100ee01d806304f6019c0428ec0807700ec030816f010a09ec03280631d55021603084fc8077018413d8129026a021427f803a810b04f40e28cf4807709ec03280631d5604a401d8331053a49ca01dc921028209ec03081290692196c44381e701aa18845af8085008e00ea06ac689026a13dc32d888700c610e406a9273066628646e9865f0cd608d411f413583ce01a4031922d22723b82094c26900c309ec1a4806100ca018c03384f1025205142e7832d03063a8412e825b026a109c0e681030846459209ac4f1069205140c1841f039904a6094806d032604a4036813500ca019c49988ab10a6053209ac06900ce2222094c4f104f60d24032806300ce0e340948ea113e63a8c09a83b487b3223c2a4886c84d301a413488e50e2e23ba13dc08904f50ed61a98894871b019403388b5111e17a42fc886c84f709ec16dc8b507be231a13dc06900ce09ec12c88ee84f73414604877084d301a40318cc507be1dc43c6851c825304a40a2813484b317643e08809137904d6032806900c6019c662877124c60f7c4558d0d118d04a6032806900ce22d447785d90e2e1f14472874b028a343444a402f805e04d41a4812882df32bc6a491b4826b01a403180670d121a1c20481351896096462b41358812116c3438689011205bc09a8269013a02e4214416f881201a40338d07196a342a017c6af00d2018c033802f08124a546258d072526478c65a92a0805f008c017886d10920c0443b402f899a00bc09440978072395a017c6af00c6019c1a1838d005e225c4498899097605bc32f80390cfa22842d183bd04f500be357806300ce15243a287470f1205fc16d80971176230445988b7005e00e43a0409780c6019c04b438d80ca019c42883659882213219bcb6d111d05be1a1889311320194031874106ca0f7476e816f1f090c0632b806300ce0f342f5911e812f15243a3817f0799008e0118097050b133400c42599a9209620a7c14f081104a6219855a812f025c1ec8844812f24ec04b834d00d2019c47f4097911a008c27a8067012e22bc344828503e624d42db820d025224ea142c097115e008c06282d100ca01a4031806710d2082413a83010e4a18bc176878d1606137449240978a921d1c3e0806700d2176449d402380ca01a40318023066e025c492890718e61e443cb918f0efe1c3c4468ca9108a2644434828501e6322c48b428580460cdc04b81cf00d20194492890718e61e4c3bb80631a023314478409788660a1443e801911ee234448483150d62196c031806709fa105c54b88e50e92202c2a486ab113a0d3419f8e1d071a3a2c41c80f7012e3bf2142c01908660c5425b86b10cb601940348063076a1e5c387874b0822152421b845911ea302c65482851c3a20da22cc3150d6200641da87970e96152421b833f25521e7425b80651392336a208c3b50f221e243bf887b10e221dc24d8e1f005e10444404437876a1e443c4877f112e226444984951c3e00bc450841184ee1d021dac06500d231cc88388f4866f008c032806912622464486849b066e0b0c21984db04c21e5c10f874b0a910cde486869f003212dc032806909361aec3c8877f0f1212c446a816707ba45f44bb87410766314c493402380ca018c011865b0d620cdc1da82c3121a23540b3843304c21f6c277883b11ce32a48cb8e30876b0cdc358865b076a10cc13087db09de10444178837082e20aa208c4f110650ed619f8019096e1ac4219826109de0ed432c841111c20c5461185e31205104600c84b700ca018c07b8ca90e121dfc2568c8b050b0a1447143b590ee21cc43d841710e10cde358865b066e0ed444b886b00ca018c40984330fb620921dac5eb0bd221346b98894866f1ac432d833708661f6c1da841105850ed6032806300ce15243a387490eee1c346548d050bf217ac1da433780d2019c19b84370d62196c20844378a921d1c3e085d912050cde034806705860cdc4964411887621ec3ed803f1045008e0348067111a24ec01188af066f15244758746804724ec1ec8845068e007c0a2806500d2018c03385ff07be23fc478834d01120cdc19c80231d590f7e034806300ce331467985d887b32234483806500c6204c2ef893a876b20bc6b98820874f13f4858439d8d1238521c3c0891152188206ac0d5090a17dc4544375a5be0a8a015c02b119e3452193c2391fbd0c461dd8a2900da351200cc31500310b960f78d76853739ac813823d20dd086611980b9162907e61898403053506e638e8ad708b106ce05292e082d708d434e8a571c1504ae1ac81bc820f15942e240d18bfe10da01ac20d036500c60b591bd064d006600c803125ee201c3db89ad029900660188601006a18ec35891490032159c11380bd0b12100c10c40198062006435880d081bf46e43d18ba481a318ec177822701fa02f40f483451a461dbc51040358d621a0431f91490c7600c411385c5017a295c1eb840307ce15ba018c63b01be00c401a8b5b0622301465f90a4806b041c358863b003200c401a86810c7e190c025812b069a) (ReplayFast.packedGroup 6 0x45444f14075866e0d3c2d68abd02fe01d42fa812882ff17cc094407593c629544c8873302fe096400c8b3500ea25ec266801e869f0cdc12c85a30de90cde2ee838884b30cdc64d833704b216cc1a7835f03e20b9c0044259866e09641a7c5bd1d2224aa12cc25906be0cdc9148b5d0b7a24ac0f8806d12fa088c5a242598b660cda059c2e70d66071c05980c50082096219bca5916d2177c7be4333a34e46948cc42238b7a131c6e28222834f194c0d387a285a7132416943318bd6177c4e242a9834e0aa2136cbd7189a37aa098c959026209b476142f18abe0b6a13dc28d143d07362388392810302041a78b7c810329f40408bd1066e01b44c78b9f01ee07341988300839b02045e8833700da263c5cf80f704f62c440e68731179507360e686af04be0b5a0e6c08117a20cdc036898f173e03dc13d8b110cba07341788bcb09e6317456892a30e5e1d4474642f1898a012a0e6c08117a20cdc036898f173e03dc0e684ef08562f0a0e6c08117a20cdc036898f173e03dc32e8c5d15a20bc4199408184f62c4453e8337039a2f2c1a78b7d0bee16cc27982d70cb61abc65b8ad1018e263c040816e869f17a413d8b1114fa0d3c01d8b9e869f0d5c17787590e6e1b2c1b88af90869073613d8b1106ae29f41a98b7d039a17b42c686cb069d0d4e13d8b1114fa0d4c4de8bd486a709ec5888337100a20343978759123a3b144c7427b84f6099a199c3311c55099e53e8bd506ca0cdc199826717a10cde5ea833714fa19648418a0886672e7c1998bd5066e29f4358834506fe29d41c68ad106a62df42f18ded131e13c46e08bc286a70ccc53e8019096e1ac432d88871ae60d4a1c6cb9f14fa0ccc00c84b7071a13dc6b9898f0d6e2f0a1c6cb9f17aa2df42f18c890d8e14621bfca7d0cb21a1c0028bc31aa62df21b2c28506650d4e4c78bc301ee10aa19bc2ef14f90cce16b83330b662f42199c2d714fa48645048333179616f4173859516f90cce16b8b9f098e123a198c5df17a90cb61a18d2686472bac2df82cb16150c5e2e1865f18fd0c06715862f0ed9026e40c809b17410b9e279800503e50b6e32e882c85a7132c0b3402386b228aa006c02300190ac6011876884fb422c2b38fd083f30f5c0fc427b8b7e012a13ac2c9057a081a134c5ff237107fe11381fe84b317d400285d6848b0cc4696423f903a07ea116c35905ea195424986ab09720e646ff42298cb216fc1054075841201d2105c2d5191d075613b86970c21070662d80f71925030e061906a837f2e9c4ca816181ee23f20afcbdd133237145d5414f85aa0b644e74141862e38ba09ac3430ab504c64ac86eb04e23ef2094c5b706bd03b607683450d6249840f480bd01ae04a42df82f28253090472140eda4b6190c00c92610d620d1407681151a720e541c78403034a2eec173823a81db32b492d86430c824984358834502520e541c7812102620e9c0768d7304560bcc2428c49045904c617590b082534984358834503d204a41bf8d2482530d14358926103d218c206ac4ef0dc903262ef8bee810b089c5f44069868a0ac2033c2450c4501960eb84f50d6631dc0ea81c080c70224501406181e6032201dc6570d1500be43a87b50f721ef44048da48047008c90587e30076008c2d98933005e1f8c01d814d0fc6019c383806500c617a403081611081019e3f28b8f0045018603688ee8077177c5198022805f019401185b30fc64aa43a1870700d2018c017885f0076003c42488570a9232a4639884d104206fc42d403b8fc61cbc1018435109100be2f587e30e4e32e2011c02f004621b401d885100c609f2017c03b00c22124017803b00c2019c09a885c80cf035435784cd05b2018401d80d5156e04bc10687410072217a030c0d500c2080c104820b00d210ec44086110e820efc0a6406185a6018c033827502fe1d54114402f807600bc0118821104e0c04419403b810a00ec0a0806102ce2464032806900c631cc3cb870f19520b0a01dc06100ca01a4033803b0f861e5428e81310252018403480671096246a098c06101aa1abc01d87c30ef21f143a5802f029e008c0328067026222f46868d05113a23941a08dd48263018401d87c30f2a14743dd806500d2136c31485df0fe500ee030806900ce00ec2ec851c807701a4033878d00761764098893280771e5c3a5878d01aa1abc017814f004601940338513118e343445583411baa23bc01d8902828300bc034806702821e4c3e085d910810506030802f1072019403486bb106d0216030802f00460504413808510710506030806500d205040af87050f1a136443e88f703cf03dc398414180c2008c032806900c621b445e84d90f2e1c3c0a041cd8caa268a0b7c655101d050665488b680c301840a0806900ce17643e2874b039a008c1ec414180460184017806500c6019c42088ab118e34343a4870d02c20532030c0d5005e053c1a0814102de01840e6892d09da10cc69341cd80d2019c12c4061839a177c1ef8061105d073642088ef02be31ac682406180d2019c0af870b0e1e1f04030416f8282008c16d4141804601a40338141118e177c2ec87c107a621b20a0c0d509de00bc0a783410bee349c017806900ce05043ae85d8828321044968135836a057c38787a50a1d04a62ef85a6805f00bc06ac0231276144c3e088090a4e)) (q (ReplayFast.packedGroup 6 0x133416181f714d507062f3881e82bf16dc0af82d9251105fe036845311e613541ce414f8b56001209cc14f001204e20a7c1390b66053c09c85bd0cce1f940bf86531aca1f520bfc139024a01b400782030b7a0704292817e838304e42de86670fd21b1c0a6851914b905fe09c85bd0bea04940bf808d068e1acc0eb8e8308262b620bfc1390b7a199c3f486c7024a01b40bf8b890bbe11fa0bfc1390b7a199c3f486c702fe14645ee417f827216f41299180829f04e490587e12222343c5f04139824a2f9c1888389025f16fc002412b89724be2092c125038204ac6064125824a28f41778969025637b4191412b825604bc2f385eb142104be09c812b02fe133435781250072053c2f589cf025e284a0bfc17f0bd6285a095c17f027204ac35781f08257023409c812b0bba32dc2ef85e91d65028e11380a2825705fc09c812503862c7c55384cd0bce2c6401c812b1635070e0e1817f03e3177c5f341c38386179c2ef8be0838704e4266803905b207c40e18a2d125e2a1a0f8c95f125e265a0e1c139099a00e40978129175106fe1de800482ff049400441518bbe0c0209cc1bf02720b0c0928b1702a22f6449c8cc082a3049458b82c302fe10d44c88203141e102c5ee815117b505fe0928b170e5e1d4449c91a6827305fc0df8125038219643a78cc702b62c644e781c3163604e458e8ecb0f69070e092840b040610d458e889f0e5907060928483147906fe0928a7f02fe00245f38b1f17be177c0da88a682ff04944b482d9181e26620b0c08d0555057e1068d5a824b057c092816117c6331c5454161824a057c545899b02c2285c2f58d6b17590586092815f1516266c0b0812502be05fc5c585e91d3a2a2a0bfc12502be2a2c4cd816105ce2f7c5d68deb178d058607b8bac82bf05fc0b0815f12a229ac0df82e704460b0a0afc15f037f16f40df415f82c205fc17385bd1256177c0af41bf943e080c49585e91b4e29720b0c5bd02c217ac0928a7f19a105864d8894313ee0bbc0b085bb000905fe2d985bd150a0bbc0df412580321334002831502fe07045358a770ec22a141db8125150d07060bf81c1003212dc0e18ddb17c1070e002817f0382070c18a8019096e0edc0f88a9708861cd462d899683e324dc04041c3862a2e9c5cc83b708862ea20e0c65902fe00140e082fd173107060028019096e083a0bfc0050586264c0b381c117810356316860a811b31d4046865d0cb60a4461a408d8cba02340f88c750cb60014953817f01aa133c14881c283e331d432e865b052235f2046c08d1abe0234002865d0cb60fe42e48d7c811b001432d8c75011a35a41fb8d85099e070e28b8d8682ff10041fe8d5481ab353c1ff8d84811b197432d829080eb485c10f40238bfe2fca002c25900460a1400280d500ea10d40bf918f000a196404687d480eb01d412c8203041a18441af417f800a196421880d518be008c18b825881df13d4077412981ee037e1ab82ef0606012e400872c800b292c0258c1b0cae001452a825900461abc266803918be4952025c00514aa096432f89fb0047096406f804b062a0edc1af8cc704b2037c0258315076e0d7c2f38d13003212dc35882c300461a8c611402380ea0964130802324a9012e094804b06be19542f3889b0bfe2bda025c07504b2037c30882030252012c4b38323146a34fc046c5df15ed012e0948323025228d402581c306be179c0f882ef011a463c179408d845a0d0c32c87910f7e0234577849502fe30a46b886c1069a101c09687a7067208341278af70ab20c3c1d9855115d102361a1808d15ed0bce11687ab0a0608342518306845b14f457b41f18cb2271c6ec8814838704a451a865901be01d412c86110406070c68c404b825228d406f807504b22a7c025835f0c22080c90b81c38bd617a44e3806d15d1012e0948a9f15e208b4025417f8cae05fa094c0df06ae096403a82d9234e303c3a8872f13820d7c30882031725037e06f80d5000a29540258b5b168604a40e1897a8253096418a80750cb61f6c6d940d5800a035206fc00504b21ac406acaf500a62952002cd13000a3b2c3da89ac800b04a4196834504b21ac42b9814d0cb20bcc2d6800503e20c5406f400584b20e0c1af832d029a0bd44be8019096e04a41a286b10cb6001406a8b57168a03dc48892f6865b15cc66a82ef065a1cec3da8521135a2bda196c659037a3b2c19b42f582520d242b9807503f20bd419681bd066f0d5c57b432d8c0e089c2b980d70bbe26b467c87b285eb0bd409442798ae609e217ac2590d620d242b9831504f105fe24a86cc826b1a2409a801e8253042c68981291a3e26aa094c1290ae616b40bf865905e6352a0bfc259003212dc266893713bd04a651a80fd138d03be344832c80eb03bc0a680ef00ea28d4350869f0d2e1a3c094835f14ea22144d5412981de01d460d85ff0caa17748dc40ef80ea04a4663835f0d421a5c347869f14ea03bc4e341298bba3032077c5dd1be101d603a85f502520d7a03ac0750d2e0964077812906be279407e837b16c904a666380ef829a01d62ff8259062a01d4350869f0d2e1a3c12c80ef06be29d413b80d71a6204a4095807481df01d418c825901de03b42d185e100460f0a077c0750caa152c07780d7025216942e290b481df096493085a301de17844d5412985ea) (q (ReplayFast.packedGroup 6 0x534047800901bd023e0b98061029a303403e40098012313203ec009165901860048bbf0012062c0588bf1013a01f45738061134e195c3ea918f011d02c600480b100c30534004818b005a2fc4188807d15ce19643ea868b231e1d2c0308183172d0276004809d05ce0eea058c9a700fa0724573407d801201f4049818b016200b45f880cf172e00142208bbe819f0024058818b00da0c840168bf1000a31845df40b180122efc344818b0162027414a8bf104da0532058c009028d02760048a2880fb053400481c7001201f408b818b068a24f42fa8259019e07040a280fb084e077c058854518260acc90d85a3013a084c24e8557092208ac9438da10c86460c2d08cb0816313c40a281d3068a0804058849d00550706004807d028f05346268e9c819f062c0a680cf00fa3a72067c00900da313203ec0090bba28a408b83bb03160d143438cc900fa0df406782d71962035c0fc85ad044e171c81a40cf8d0e150447480ce80fb002408b83bb1452062c1a285dd04b22fc434381d70a8223a45eb800500fa0d34067c147093a1b0c1e284210762033c0e041d78012062c1a282d703f206ea08bc00903160d1457381d7134e078c2ee85e904b2045a0f1c00903ae05346268cd915cd075e0048bbf0cae2b9c18881d7031605343ea87f3231e498c03041d780120c442788bbf0cae2b9c5cb81cf029a1f548c781d700e6018c93f41d783160d146a08186839300fc5eb41c7998e0c820c5c14d0012056c51341838316237a0b9c0090621045e0048bf104962f5a062c4510125008e300802281830c4c1188a57003902ce5b7898c81530b5416c89d4813b13c421380a91ca50026914800904be080c6cb814c812b4894538409186160012047ca810299021e2fb845d010e115a03fc261012501de272809280cb07ac93883e680c70ee40024017805a0d1c344868d0d0e005c0e78064802f0d1c00b81cf00ee0224031809080ef1a4434786891a9a116c0c140178d220d1c0e780170d1a073c3438689005a0d1c032c39124e22abc0484017851a005c0c140638d0e05cc1bc402d83920194031802d018a023a016c06500c60f2435981c903ae13d4284826b02a60db414885c91f52355c04a81170e261b6403f8edb018201dc0168e5a80ff355c04e82931cb63f84121906280cb1acc90184f50bea07cc03681c703c60194059807f24e2122409d42978976001214ac5f709e6045a13dc55d001d0666532800480cf1a7c0cc403b9626177c51d8659064600ec6448c7d0e6e1b1c2ff8067086901863c792a304060182046c08d10a909ce0468ab284cf023448a4261811a1f6a12cc08d0aa5095604683a484a70234551424f811a45a2116c08d083508a6046853a8447023469541fd811a07f2107c08d110d08160468c5c83ef02342e541f1811a1b8a0f1c08d0c19076e04686d4838702342c841c1811a09520d8c08d0b99069e0468cf6833f02347094175811a05d20bfc08d1865039604680e482d3023470e4139811a32da08bc08d22d9000e046800281f302341d4409d811a0a5a04dc08d0d49003e0468650801b117c2368ddc80130314007800d09ee01b42de80050136007c16986650fc600241a38ed519420cc40e783590361026e0468009068e003c27b85f30b7a183474181d70aa6191c31e86450c92024c13983b30bde2e7404d81170a4602741c28bff09ae0bac3ee8e670b41026e26486c915a5003606280050cc6003c2f98d61076648a4004800f0b7a053433387e30e5e00344c4899113fe0b9c169816717ca026a006c5bd0cce1f8439c87e90ece1f8c3be84c905de3ecc25384ad241e126424b80f9080a081411c800c826713bc04940c5801216cc68180c5000a0aa42dd8ed4818b04e40bf80c5000a0b4c88681a70fc5031609985bd00c6075c1a2816901e6313c13d80c5069a213a0b4c1330b7a199c3f1872f00c604e40f1830680c7023427a81d70d660d142fb816100c6384c0448cf50aa6360c22d821b1a9904ce04685bd0d660d1409c85b302d205fc2fb81610aa6024c33387e30e5e1d0c0998c1082ff16f45bf41698b7a16cc33387e122222dfc35981611536258a09cc0050b6629bc2e086670fca194c54489b5068a04e416186b303b6104c0a641398b82199c3f58a9714f5049684c82411c71024e04981c1027205a40028125033e2c5c35784cd00722c6c0bf842d0bd6273a0cfc00501260704587819f08862c6a0cfc1690272024c0e08125147a056c4e7806d033d05a604981c11632024c0e0800506460ef40e08093000a16d42bd8b1c812705a409c8019096e04941a3809305ba059c1a692f88127070c04981390d6204941a38005062a09e413b85bf04cd024e0498005077210bc09c83c9062a07c20e1c093000a04e43588125068e38c43c081cf062a1b1c1ca82d1038507c60b48093085e121484541c381260d740024169827207240924093827204940e481c3012604e409286b1068e073c18a82dd08320a54005816919e9065e20680048127001409c8019096e2dac52e820f170a12142df822913d217d4049819704622e1c0dd82270cf640a20e1c08d024a04e4358888717060d1c0028b7705ba0d3403e41c183e2070c0298a77000a04e40e08a850cbe170c63f82c309fa16fc25f90fe83e3014c0858a868387014c53b80050272) (ReplayFast.packedGroup 6 0x6609785e91105005e0038323015a29a2003c009062a001a005c1df015d001e0048017000e0a1400582ad003212dc0dd8081004237a40b340178012001c005801907ae100c00b811b028500860048007003212dc0108735005a4684645402d8012002c00c84b7126e0252010c009003212dc3ff40078012001c005802d050a00841a286b103d202f45fe8019096e4bd46ed8260805b0024097828500160ab432c8019096e03dc0b38c7d126e2ef2010c12f055a008407b802d067e082c004800b0d6209e44fe402180120a1400382ad003212dc01080fd126e2512016c12f000e0ab4016820b128100b6004828502ce04bc156820b13ea00fc4df40218016001c156815b128d002e010800b005a3f4400490a5076e2b945cd8bfb032d00b6010800b040600b40049261076e001c00c84b707021fec5a58155032e163c05e402d80120ab41068021076e001c09f8041005a03dc0b3803f159100b60048007055a08341db813f008219644ce881700c1008600483b7000e0ab432c8019096e1ac419f8021041a00b409f803501ee267440b8c22806b002400c84b702ce376c5dc402d80120084016804d00120ab410683b70d12006425b86b105de48942158e050e6a018c3c184a9092600d40ac8065171900d600482ad041a02fc01a885916f500b6016879d0e5e4894156402d8012006425b850a80430024010802c80cb04cc102402d80120edc00382ad003212dc016828502ce2f24182899c805b00b41568dfd001200b41568019096e0884026c28502cd00b600492610b460edc00382ad003212dc09f802d02ce03dc4ce898b0bce06fc0508fb2808302cc156402d801200861568019096e142c3ce872f0869002e01084d300120064005852901a61ca4246848508da216422482fc8043002400c800b0a52034c01083b70e52123437680b908da00b48a78631043a0bf2016c009003214a4069848d01720edc15c4021801200640058529042e008437683550012002c06980190a52123423580b90dda001c2a6921b00ca0cc41c580150355008600480190016085c29480d3091a171437680b9148d005e13a82328017002414280090d6234cc5dd854d068a1bb41034007839e0d7c09f8485027e00241a386b1072a005c71d805b00ba01341af80411d9e0e3c15f81530016065c845871d00422ac484e80071af601e41cd80bd21521b5c15b84670eb60ac420a8189214a11e461f400b80120d7c00b83c90ace03b40054021801249840768d6c802f002400583470d620e5400b838f00420a04066817102f604840d28a9d06762eea010c00906be002c1a386b1072a0e3c0be80f30202061c0108283005a3d6c43f402d80120d1c358839500160a0c03f835f005a121416f806f002e0e3c15f8019032e03b40e5866f061e193c0fe402180120d7c005802d090a01bc1a386b1072a0e3c1a682ad054201a401083c9025a068446e819719fa11ec2398ab107822b120c3c009068e1ac41c7800b02fa04041af802d090a005c0c382a100d200841e48145065e065c076830f0b89061e004800b00320d1c358838f02fa04041b6835f005a121400b8313058a097411d866f02fe08a40cb417d830e05f40908245087d002e0048285003e00241a386b10015072e0e590a486db002400986b1068e0e3c0818e9b02410d7e00486b1068e0d7c1ca9317050a083c5dd41cb980a072c0cb407f80121ac403f43658a7e17f41f1435f80121ac400b819e855b002400c84b7027e0ab4161435d801208cc001864b0b2d0806100835f21bd08061ae81f3040239721afd0ed000a39b21aece550482091c12490191fbe4b1482e4359a1f60d4e73581f321b90bf617e908e869f0a4c8494057828a015a110c221191905460a88bea866f002432f85c304ee3a145e74257846608c405a82568663002415a921b03aa397a196c1bd01010c86190832d1c8e088c860432d83d600147254321a176391412590b6862338d4840824b044641f48de907a861f002432f80f9038e093a185cd3311da20f2180c2932131049605e81250c6236bc14942fd9c7e001484b42f5801203bc0b484848417196410542f3998e252a175c2c3198e2672173c0090cfa197c01842dd83ae1b4a07fc6ef01fd0b5e71e908d000a4252163c65709261b02159c1d3037e0b1a148c5f505660a4465e818a84bf03dc12f42d3835230fa163c0cf18850ae61198354856717d41d142ab8b8604ec15c839c8553375c0f78e9e852b1f9c090400d801a1212149d0a7045638ea148c18b1d32024a146d07b000a41f2136cdb91e3e08ac78a414783ae33c2062c0c50126051c01542618c02269212fc493095504fe1428008819b0e5404d80cd052604fa12cc367103a1232002c3f30009092e1fb800480b7016c002405d80ba0012115c3f90009088e1fe800484030fc400241f387fe00120f5c3ef0009078e200800483bf0f7400241d7897e00120e9c4c5000907262688506838f1344250409389ce024a0e0c4e90125062e2758092830713e4049417389f6024a0a2c1450125051e24e8092822f13c404940bf89da024a055c0b5015602fa07dc84306bd037e3248222801300243f78d1c819f16d400240b1858e0b0a04ec3f50009006e161801b02b2485a018c0310009023e13983ec80fb09cc3e84061888a0012004c06100fa)))) (q (q (ReplayFast.packedGroup 6 0x22158ce7100110abe0038de4855b001c6d7427784ee0022150c00719c10a4e0038a38850b001c41a4283800e0eb2140c00705ed09f6003881c84f3001c4a44275800e1c6a139c0071225077600381dc84e3001c623426d88a60022132c8f3001107b600381ec84bb09940044255800e2aaa123c007155909160038dbe8483001c539404f800e013a11fc611001100460038010845b001c2d4422998a60022110c007184d036e00380da843b001c957420b8e220022103cd1b001107f693d800883f71a1400441f5800e1f9a0f9c007069507a6266800883c319f400441d58cee00220e7c6af0011072e3388008837719bc00441b58cbe00220d5c00712d506a60038b22834f001c59441a5800e25ba0d0c0071655065600383228323001c57d418f800e28da0c5c00715fd06260038afc830f001c4b6417d800e24fa0bdc00706c505d60038b2082e3001c174415f800e0d820aac00706d1054e0038a42828b001c5204143800e2c9209fc00712e104ae2e180088237001c171410f8cf60022082c67f001103fe340800881db001c4d440e7800e274a071c00713a9038600389d681bb19d400440d98cf2002206ac0071829031600382e3042e3f12057c009015e3c7c1c080c51e2a092c6dc40c5818a46f400480af1e3e163c77a85c3018a36e41cf8e1b1dd5031600480af1e3e0e0478782231b7102be06280d5015e3c040038c63158103562d1826c815f02bc062cf0f03e636e2057c9a10c323c8204bc009000e025a045c0070bd2177c58040798012177440b8611134901a6003815f064500860038021006500ee01f89848067001c00480790066024c0348657011600ec97a84930a1617ec3ce879f0efa1e2425380af09660f5418487c70aee290c62a81bf1481022e1ab803280d3001c25c81e0806701e401986390012016c862867b025e4322019c04500f20d3403480c500fe04ac69c800706ce0d8c40e81a51196016c08981a5021a253c54e801300660cec04540c5800e016c034811301b60b2440e81a5053a0d8c02280790a120d0c062818101c2045a062c50901c501a603480c501aa001c096834d06c6051466d8a6881ab001c096834d01660d8a062c34d008a01e403f812b018a001c4a7803b008212d46cc40c5800e14241b38dcb096e048a034c34d00f201a403f812b069a029c4a781b506e61d5c3d0850e80d3001c0a9834d008a01e42848363103a0c6403482d31e3a3db47c480d90db6356497c84b901fe1bfa034c00706c60d0c2848117093e0bec3278068808b001c03c8509008a0d8c07380dd01aa040c008811701da031400f40ed800e08fa06ec00701ce011402d83630632207408c810f069a03cc03c850901ba01fc48f82d3000e3db47d68f890db606d401d40dd800e011440e836701ba0c4c07688ca81bb0024003804500b60d8c1a1815300f2039c18c881d24f60464087850922e2193c32181a701da0da461f82a5059a3db40c88f89204e410487e80dd03ca17fc1f040ed800e01140d492b10535039e0038045103a0d9c1b180790a120ca419781a111460a7416480d501c70514070cc3f0535035606a807903a601fa06ac045069a4be403c40a7800e00ea022c00701e601e402d811d021e04ec02280a7012603547348f6b1b220d5c1869025062640fc07380e3067a382c070895b135236b47f482711dc5038e327864301c608b47f4824320d9039e1a18145067103560538079012612e400383570075029e004804500b6047403c8509218a392405390c90cee074c125822300fe42fc85c8103041e477a059cd3702890116003805b00f2047404a90c5218e392409d80a7219201147ed824303a64bbc1914045801219dc33881f501ca039c0728045020a003c0598199019b09cc5fd40b38ace09548988216814f078c724407985860024053865f18fe168c26686af007201e4229807f0cae02cc0508ad524a902ce0038657148227042f381bf1a521cec8b080d51929029e0048007099a114c03f80790cae029c52180a116e6298a053c0790379028600486af194a33fa03cc009000e114c03f84cd0d5e0d5c03c865f007231fc52085a3037e0aba03cc009000e114c03f84cd148600ec14b8078812b001c1ab83c68127001c1ab832280ff00fc4a6407980f2077c874407b837e179c68b4079980a43d2034c093031611d40fd405b800e01fc05e805100f2025405c80a71c760284849871d08f6427485482b7103a41fc0348ed700ba016c120904918d2429c92682e10dae1be47678ab100f5028603c8e3b04060f541498005032e09f4572409580fe01e404a833707d6424c0cb85670525025603c8ae5173645ac0cb406980d206540c78f51022a3e8203fc00900f201a40f784cd243602d405c8505214901e60aa80bd001201e40ea807f0806412203fc07f1fa101e67e88079209201fe1218e3a80f33f4471d824702aa429c05e85c50b1e0af4037c331032d01a600480690ebe428c71d824b2126163c05e822321161be40aa4069a14601bc0348e3a80df424c851824b1c7501a611191bd2115019622a817480c300a4467825d1c1501367f88e0704963f9a020c0071d8a00ea01fc007064600b43a78166806b0b6416e402d805a001c32a832306ae3242016c009000e0c8c1ab802d14de0c5c0de8a70805b001c010c0530645) (ReplayFast.packedGroup 6 0x6ec13d404181ee00fa01ac4570362021a005c69b0d2e0c4c15482bd258a0aaa002c0d9001600d4020806500b60ab40d9921b066200a456b82d9000a388a032c33700b6003424282ad09a60d5410b863101ba067a020c195006a002c06c8065025e016c15681b300810196095800d01ba029c249805b090a34cc0d9820f02be003406e84b709a6067c10b82411f9601ec12a40419c8218c48278243056a3f5a01ac0d9006a121402d4035801603640068035041e030406e823b024a18c421282c507d900d600584f701b2134c006817b006a08d4201823307ae08c493980a501722f4c014848d07da091c1228197029e04c422a830101ba019404d8179024100d627b84d3001a00d40cf808900da17dc06e823b024a2e6c6f04035817a05ec00684b702360844223863106aa09142e2807d2376159c50582d50282001682380052089002e06c800b025e03e401a80f5055e016c15684850be601040d9823280830034318835503760bc201ac1b504ee150409586970d1a0b6c786400b81b2033c058800b032a014c03f400b801a12dc00582ef006a37ac6468150806b029c05180808017003425b82c3006a06fc256877b0f0a44443c38759001601044a7400b801a12dc293800b02a502c606780d901e603fc05e8227016202140a9874f12a90216029808481ff036411982710241033e00680d901fe037408e82c300fe00d40df80cf212239043e48ae51b3e3f5c14a8243209d047606c8cc7001a12dc01d811d01ee041e241818681ff06d406c800d096e04142d180f901fe041c01d811d823a0544093cdeb03ce029a08ec98d1bd62672083c5e70aa904060df916281ff003425b82c300fe00d40df84ad0efe0f3a01ac953028a00d453d40f981e603d606c805b05c6048206cc1e9001901ae8489089045638da030c28d1c690036030806b00190186030811a80d70364030811b00d603d407c80ff03be02a207fc06105f103e6093904a81eb016c0358cbf212d036602d851f0a2a0b7a030c06b01f2016c65f80d900c203d42e281cf0ace03fc15c824d053a0584188822d04ea0a5c34a40ff80d6016c65f80d901f217142b3806106a903e60fd80f480d706d407f81cf0202055a030c169062605b403081b5056e03fc1728e9e80c305a40b6806b0462295c1eb821917da095c00a8061020e03e408e8bd30c02091a08ed087023a3d5a0b6c2b9058a11da0b4c313053206d415b80ff0d2e1a6c60c82a881b3036416b4157836a03fc0e7800c824f092c711411d895e09d2081c2d90321003600680f580b603d465f80af0102035c19585fd2136092c721400d836a03fc34c86970206003402d4103856e03d406c8ae500b634cc61c8103020f38e40ab90468207092c71f4101855a016a07cc81107ae2de206cc0d91c72088c84440d983d6092c71b40c39c9242fc12590c4815f0a5c0eb8166810b065407b81a4808f19644f887a3100a1a9c2ff8260808b011402380850281023e32b865900fd021600280c280371fe400d404783d6088c71440459c4e416c125905e807312140e78091036a0782008c05b015e046408e8011039e33fc136852f0ff63124018cbfb0331004602d80af023a004401885dd1d3a0b0a018c02100b602bc08e803105ce168c0e98e69008a066486d80110072163c494828f01b1011601b8fe9048608e483690250f32100c0958e5e8073016c057813b0d421a5c17381cb00fa011c08385a3008a00e406c82c31cd2385c0e9822714e1011e34e804704a60662022c69705ce041c2b180448073016c34b82e700fa041c0e585a30d4204ec1d98199008e00e4010407d8be61712023c2350466295c34e83350172023a01cc063037e03647348e171c06074c10480850bea27aa008c05b015e011c0cc8031002200e417381cb027603e40808103024e1b7c03e808f0ade0b1421e829a824f06640608126826b37341118f6a824f0fac60282c5053503e63fd83e88023011c008817b01f2436c85c822d03a609e207cc17b01ca43141118e4881cb08b40df825481b3088c1fd8308802302bc02d813b00620b9c0e58047033217142c080e50b1e00443fd8dad06de01140dc802b004206fc0318b8d14c21cc44bf402b80560652022ce55064e4062015c1bf00c60622008c0af02760394018810302d20d0c008809b02da04d41a8802b01f20bb47158044808f016c057803105ce072c09d804716960f2472f87c903b60bfc0b487fa808f00c401c80af008e0ecc02d813b05ce072c2ae82db237a036404d8127022e05fc176802114021e1439b82fb03a63d9217dc303058503661a1802101b20a5c13a832c81b305ec87482fb218900c6057805b01b207540978e6d21ee092c11190ed21be0e7c5a5804700620944732430980b63fb40878fe8800f001c1854125800e0492182c00713a10bce00382f284b3001c12c42ab800e184a14ac0070529002600382ab0011006e003801a8153001c05442fd800e4a6a17dc00710dd03be0778008826b04d400441418282002217cc00713990bde00391cc8187030c0044039807200220d7c007035d0ba600389ba85c7001c47642e198fe002216fc3ab00110b7600382f8849b001c12642d3800e107214ec00705390b36205800884a30944004428f800e0a3a162c00718c50afe0038e088573001c95842b7864a)) (q (ReplayFast.packedGroup 6 0x7f4001400983aa000a003c1cb0005001608780028003000c0008009001604ac08783c9000a06642c780072032003c82e811b227a0bdc16286dd057609ac1528da1001a391418681131b91003602890e1217240f486c81e50ba6119c02e800c801f001c0058009025600041e4823d1ca900361ad8c06800f000c003800b02560004015810f00120f240cc858f20da409417b82c50dba4314089830d0269001e0048011094a0082000c0090276000c007801b0012002c0ea810f036a004c279852d000205ec04a80cd01850006001800b0256003c00d8013002e043c279800903aa14b42d181b5035a05ec00685f7006a11d40468001000e030c1d981ed00aa0952006c0030256005c0ea810f0b4600340168097018900b60df84350e661eb404c4017807601fc10680168027003c00d8009001604ac0d681f503ba09c40168013000604ac08781b50066074c01b81990b1e24a201bce5f243624a2019c5f70586087c1758a8101ee057439a81330e1a00d40b1808d00e618cc5728e5f1801006e004800b025606b40c9801b002600cc01b82c301ee3a742ef822e806f074c0088cdf1aa100ce175881703a63542016c00b03ea00240168031000604ac087803302b209043b282d920d900ce001812b03aa043c2d180c50202025a018c03f128100b60058009035a04ac0c98013000604ac0ea810f0bd61e8c3a892bd0482031402f82b3012d006e001800b001204ac0ea81ad02c2003400d82d50189006e001810f006200b40c9801a806302840be401b9612168c4418d3f01d9003e001800b03aa067c0018009001604ac0ea81ad04da064c1078b0900421e8c00d81d3036d0026004848503a2003a015c2d90055003e001800b0256043c06980091aea0f24622872900620c841a88033001e018c0df82be806701fc034803a801f438c72c824b21a9002600180d3001607540da800908da30dc0078205000305ec0008266801f003c005812b1611003e001800b1afe04ac08785a3035a003c01b821700663f1c1118df6806f000c005812b001e085c6bf800908da168c0d6803315823f02019c1370481003e004805b0006002c0ea810f012e06fc39492a700ca0be2004c00300161ca4095810f0b4606b40898033006e00246bf8b09001e37ec02d82d9052e09047f7400f814e0be409b4009800600cc224800b03aa0024225809b0256397c08787c901a601641d981130e52168c0da8349040a06c40a482ff038205ec0e3800f0a7201147008483014d01160f68095045a39dc12a403380060464005872902560754087803305c613cc022820502f60c8407281ed012a08b407b8f12808b000c005872903aa043c2d18d7f008a025c02d82f9037e019614b90e28067000c00580d30e5204ac0ea810f03a21234107827d06420b4c07280af21c50026001810f0e02002437d81eb0df900c60cd81548017000c08f800a802f00fc03f81950ea62572005c1b503c2073c019801703ba09c43078031036a07840e780330016005c13881dd0d1a183c06f81f10b35017e1618d3f05d500c60da89ed0a82384200bc003006606d40f0869b0d2e0a0408c81131ca2071400b82c5043a326405582c10c9a166c0da81e10d1a07c200bc1b503c21a6c0198697039e005c0b2806500160c4c1458d9d047e0ce490d820301720674018827900be415c30d90cc806300c482b90cd04923932018c03121fe39bc124907480cb000c08c8033036a078434d86970502044c00b8165010603c404481c5039e16642ce847b0a0a0ebc14d406199661cb202fc0750585005e0da81e10d3600cc34b829f062601c42a081b503c21a6c0198697053e0c4c1518375038a0a040e7821b0092005c04e859b0366235a018c22d097209d200bc003036a078434d869700660a8c1ba821b00922e6c14f83130d32044c08c8e5100e2192c0c2812d039e0e1c45480311b422fec03b801702ce040c031835321cd005e494814703a6005c07d405b85b20652019c1b503c2073c3468033190e06cc238846d06ba166a019c1b503c2073c0d6811b006200cc0108659060a074c87b85110f3a186c3d14031a0da41c40f18e2c800b161c0e68004804f36ec781823d1ded00960f48090802701fc663803a801b327c120400783d2073c018852c800b000c0cc810f0401000e0028003000e01ec00985c500ca003404f8196801b003400380130b8a01940dd8005055e000c0f48d3325a60434074800f0abe0d52009c005001a001c03d800303d20492003c003001a07a400380130b3630f402d4013800a003408881b5000e041434c8d39022a1a6c0c0868d00060cdc0f4807d010e1f6408680b70049001e006800503d2001c0868d3300b5001e269800d00060cdc0f4800501d203ac3e483db049e065c15683548007001400182c901b5000e00681e9000a028c0da80070b06163c269800325a602d4699806e8007000c00780b500bd001e05181b5001a001408a811103d234e408286990d36060400987d9021a001c05b834f004b2b041ac4013800a028c0da81050d361a340128013004e03a407581770386003c2a087c900d6039403040a384ae0012043c02701d203ac3e48bfb049e0d6203ec005001a044456b8027000d01ee1f483eb004e02dc0864065801a0abc0f4800505720b14156810d25a60fac074834f032e) (q (ReplayFast.packedGroup 6 0x4006812b0006006c0078010800f0004001800d0256002c05485f5002e05ac1688689000e001400d848504b20024227805b00ce157c16d80cb004e003e07b83570349002e000800d000a006c001800b055a34cc61c907480170034095800520da004408d82c5057217d400b90f5187e045c042400180421134007800d0b46000400a801b0016196400c80130016006c5848c0c8027002c16c80f300361964680801317210086226800d0b46005400d800b0cb20b6400c8377004619640098b910042031c57140238cb2004c510400980120bd2010c00903ed007e0048900802f002409c4015802a041c00a803b001604a400d4015803602b4005c44d0041000e0058015002e0d242268573044e007c344868f000609540fc8cea8043069c00685a30595007e004800b089a042c00a8017033e06241b281a6803b000c1cb400b8216005400b80090016001403685f5069206542b9822703f21bdc1328e89090a045c81281d30322103c0a140178042005400d810b0c02002c0028227032a15cc00e816b01ae005c817401d832a180400585a3044e06f40f6801f01ee316c3da91d700390086226810b003606540c380f71a46069a00fc03f0e5e316a00ec57d0afe18ac25481eb0955005600d80fd002a00c400d810b02fa03dc69180e0802f0a5c05340158c02113400d82ef044e2afc00a80fd01cd005600d80fd0012002c2d1801b037a18041778227157e09144808285054d0026004800c801f1714006c00d0016006c1018ab7001e17fc019400f8036003410180610869002e00a802100360034101815b156e0654007800b0036003410182a1003e34fc0be4015801e006c0068203002a056c55b81bd032a038c0d085df1a7e069400b806d0316370408b8290802b002c1ab8195002a0b740d085ff03a64bd200ac00d07ae16b430083a0801f006c32c800d0406346400d800d0406179c2ef800f156e069a007c023002a007400d800d0406003c0148434801f01b40074023803a006c0068203042e222c8ea8023086a1cb40149111036a150413f821503de08942fd86a8804719642ee9254803b006c00e815b0489007600d8cc704aa005432c800d00da09cc2f4800f1522091a00ac00b003619640068203086a1cdc397868b0ea2177c00a827903da3b1417e4015801a080c00d84350016196439b868b0e5a44440bd86a90c2a185c82c82ad2191002e00d800b002a13cc32c800d04060d5c21a808b22b9005617081b5001613cc01a801a80170074170863d039e006c32c800d040600541a0813914ea177454a800a802b00540258434802b0b8431f822d04ea005421a81ed0e6a1cdc69f878302de097c2ee8c9704a9005617081b5048e1804116863d039e00540cf8255063a09ca00ec00d0406007400d8023086a1cbc3a8918f0e6e073c170863d042e07cc6ea86590d1634241428273234d008e00e817b001a0b840da91bb00464b5c8ea811b07ae07a4136820b004a05cc06b82cf02120f2c01c4025801a222c10587d90036007417081b52376080c01680f3060e009439a802b07661e0c500822c805b07440f48122803b007400682e1069a006c1018435005706d4014c72d0e5e44443a886a9107e469c110401d801a0b840da91bb00464b5c10a801d001a256c08d82e1036a0f5c00d82030b6201040ad8ab702f9008e024802480170b8432181b5042e2e6c705800b0049006e00d836b0525008600685f5045209741cf8250802f04b4059401585c218f4132400f842617d411491df04b90036097800f039e0b840da800d002a024c04a8021002e00f41ab818f051205840764017801e0b840da800d002a008404a864303d2073c00b8145040e053465086a1005d005e00680150126195c16c801680430d5c0a94015801a003c17081b5037a120c0a9400d8046008400782e1036a003412a831b048d0036011834d0042003c1708643036a07a40e78029050605843fb8e0b02d6096c006801519da0c7c0b8401583d2068c00a818308de11e40a586090139005617081b503d2073c05d81c903b202fc2998014801b09b41058057027a0032014c023004200ac007401599da08c400a802907a20242015c11b05c206d40f48ced043201341ab82408047008400782e1036a00ac7ee820d005a405411b9059009e008a016cbed0047008c867402b85c206d406a89831bf1008600781cf03d20ac410385f30bba0b8431f8cef0cb2220c0ca83b30bba0a1c17081b5008e0ecc2ee81e907ca010a007c00f004200ac32c82ef005a0b34677806d006a0d5c04581950a721fcc16380a6806b19640de8b95181a2e5413481a0805b00ac0168c0d1efa00ce66381a6805b00ac2f385df00a6069a015c02b03261dd4131814c805700841668ca101ae300c6c7889a8043003c010801f029a32840bd80950bfe350c8dc40218042014c15040218cb2046c00787a3100a007c0bd815b048a416417480d1035d003e00782c3004200b40d5402182ce0b0c07b8c5b1d3a1cb439785dd0bce177c88887510042255c0ba4021847e050c6f18bee801f00840078195007e00b2007c021001e00ac016c357181a177c19980788057008400782f3014e056c0c38deb02fa0b3404281ff027d0086047801b9a3a053200bc14d002717fc0c6400f81ee049a006c46f0391002e024881a8007) (ReplayFast.packedGroup 3 0x20034095801b0006120c0ca82ef001600140d280091bd9001600380010be60034095800300da03bc13680a90236091c0bd826f0009002e000800d0256000c0038483032a006c00e818b00c617a40ad828701c609940d24005801a001482a905304963892004c5df0341001e0048007000200340958003048e006c97c81a901923032004c001001a04ac0018008800f0004006812b0006001c004c0af0101001e000800d0256168c00d86590006002c0038009003e2e5421882cb0341002602d80090002003409585a300060b641e181a08013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33579 : (runProg 6 (evenMask 217) (s33579,get4 s33579 0) p33579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h46 h47 h56 h63 h64 h68 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33579 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7589 u28 28),(R u1 Z5 1)⟩,⟨Z859,(R Z5275 u106 106),Z859,Z859⟩,⟨Z1838,(R Z5942 u47 47),Z1838,Z1838⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6800 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z288,(R Z4291 u90 90),(R Z7737 u28 28),Z288⟩,⟨Z1105,(R (R Z5388 u90 90) u107 107),Z1105,Z1105⟩,⟨Z2058,Z6188,Z2058,Z2058⟩,⟨Z3120,Z6890,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4574 u106 106) u117 117),(R Z7850 u47 47),(R u76 Z467 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5604 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6460,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3446,(R Z7123 u40 40),Z3446,Z3446⟩⟩,⟨⟨Z701,Z5007,Z701,Z701⟩,⟨Z1643,(R Z5723 u107 107),Z1643,Z1643⟩,⟨Z2642,(R Z6685 u40 40),Z2642,Z2642⟩,⟨Z3712,(R (R Z7359 u28 28) u47 47),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4055,Z7614,(R u65 Z29 65)⟩,⟨Z917,(R Z5299 u117 117),Z917,Z917⟩,⟨Z1902,(R Z6004 u68 68),Z1902,Z1902⟩,⟨(R u56 (R Z2901 u40 40) 56),(R (R Z6824 u40 40) u68 68),(R u56 (R Z2901 u40 40) 56),(R u56 (R Z2901 u40 40) 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4399,(R Z7757 u28 28),(R u71 Z319 71)⟩,⟨Z1127,Z5510,Z1127,Z1127⟩,⟨(R (R Z2131 u106 106) u107 107),Z6266,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3208 126),Z6920,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4635 u117 117),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5632,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2490,Z6529,Z2490,Z2490⟩,⟨Z3522,(R Z7166 u40 40),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R Z5038 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R Z6723 u68 68),Z2665,Z2665⟩,⟨Z3762,(R (R Z7448 u28 28) u40 40),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u117 117),(R (R Z7679 u40 40) u47 47),(R u65 Z67 65)⟩,⟨(R u20 Z980 20),(R Z5346 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1955,Z6037,Z1955,Z1955⟩,⟨(R u121 Z2956 121),(R (R Z6846 u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4447,Z7778,(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5534,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z6324,Z2248,Z2248⟩,⟨Z3323,(R Z6979 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z631,(R Z4927 u106 106),Z631,Z631⟩,⟨(R u126 Z1535 126),(R (R Z5666 u100 100) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),(R Z6592 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7220,Z3589,Z3589⟩⟩,⟨⟨(R Z783 u12 12),Z5227,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1732,(R Z5789 u107 107),Z1732,Z1732⟩,⟨(R u20 Z2686 20),(R Z6749 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3806,Z7514,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z194,Z4234,(R Z7709 u47 47),Z194⟩,⟨Z1070,(R Z5367 u90 90),Z1070,Z1070⟩,⟨Z1976,Z6104,Z1976,Z1976⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z6866 u47 47) u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4515 u106 106),(R Z7811 u40 40),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),Z5570,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,Z6404,Z2336,Z2336⟩,⟨Z3380,(R Z7024 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4972,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1600 u91 91),(R (R Z5694 u100 100) u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2596,(R Z6636 u40 40),Z2596,Z2596⟩,⟨Z3644,(R Z7269 u47 47),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z5252 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5824 u117 117),Z1791,Z1791⟩,⟨(R u62 Z2777 62),(R Z6780 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3858,Z7544,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R Z7593 u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z875 20),(R Z5280 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1873,(R Z5968 u68 68),Z1873,Z1873⟩,⟨(R u63 Z2839 63),(R Z6806 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z293,(R (R Z4299 u90 90) u117 117),(R Z7741 u28 28),Z293⟩,⟨Z1109,(R (R Z5393 u90 90) u117 117),Z1109,Z1109⟩,⟨(R (R Z2079 u100 100) u120 120),Z6208,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6894,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u27 Z509 27),(R Z4591 u107 107),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u27 Z1353 27),(R Z5612 u106 106),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2454,(R Z6476 u40 40),Z2454,Z2454⟩,⟨Z3454,(R (R Z7132 u28 28) u40 40),Z3454,Z3454⟩⟩,⟨⟨Z705,(R (R Z5017 u106 106) u117 117),Z705,Z705⟩,⟨Z1651,(R Z5728 u117 117),Z1651,Z1651⟩,⟨Z2646,(R Z6704 u47 47),Z2646,Z2646⟩,⟨Z3719,(R (R Z7389 u40 40) u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4074 u100 100),(R Z7625 u40 40),(R u65 Z33 65)⟩,⟨(R u27 Z928 27),(R Z5327 u90 90),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R Z1921 u117 117),(R (R Z6012 u40 40) u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2936 57),(R Z6832 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4406 u117 117),(R (R Z7762 u28 28) u40 40),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5514,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),(R Z6276 u40 40),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z6927 u40 40),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4654,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1476,(R Z5639 u117 117),Z1476,Z1476⟩,⟨Z2498,(R Z6544 u28 28),Z2498,Z2498⟩,⟨Z3531,(R Z7183 u40 40),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z751 71),(R Z5195 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5763 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2671 56),(R Z6727 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3776,Z7466,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4191 u90 90),(R (R Z7692 u28 28) u40 40),(R u65 Z71 65)⟩,⟨(R u20 Z989 20),(R (R Z5352 u90 90) u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1961,Z6052,Z1961,Z1961⟩,⟨(R u121 Z2960 121),(R (R Z6851 u40 40) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4463,(R Z7789 u40 40),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5545 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z6348,Z2256,Z2256⟩,⟨Z3337,Z6990,Z3337,Z3337⟩⟩,⟨⟨Z646,(R Z4933 u117 117),Z646,Z646⟩,⟨(R u126 Z1546 126),(R (R Z5672 u100 100) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z7240,Z3595,Z3595⟩⟩,⟨⟨Z788,Z5236,Z788,Z788⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5796 u107 107),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6756 u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3826,Z7520,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R Z7715 u47 47),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1996 7),Z6128,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R Z6874 u40 40) u68 68),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4530,(R Z7823 u40 40),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5587 u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2345,(R Z6412 u28 28),Z2345,Z2345⟩,⟨Z3386,(R Z7085 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z683,Z4983,Z683,Z683⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5703 u100 100) u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2607,Z6646,Z2607,Z2607⟩,⟨Z3661,(R Z7278 u40 40),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z827 1),Z5260,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5838,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6786 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3862,(R Z7557 u40 40),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3907,Z7601,(R u65 Z20 65)⟩,⟨Z897,Z5286,Z897,Z897⟩,⟨Z1885,(R Z5980 u68 68),Z1885,Z1885⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6810 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z297,(R Z4374 u100 100),(R Z7746 u28 28),Z297⟩,⟨Z1116,(R (R Z5399 u90 90) u117 117),Z1116,Z1116⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨(R u126 Z3198 126),(R Z6898 u47 47),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4603 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5620 u107 107),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6496 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3469,Z7148,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5025 u107 107) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,(R Z5739 u117 117),Z1656,Z1656⟩,⟨Z2655,(R Z6713 u68 68),Z2655,Z2655⟩,⟨Z3737,(R Z7413 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4082 u106 106),(R Z7630 u47 47),(R u1 Z38 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5335 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1931,(R (R Z6018 u47 47) u68 68),Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R Z6836 u47 47) u68 68),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4422 u100 100),(R (R Z7766 u28 28) u47 47),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5519,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2210 u47 47) u59 59),Z6296,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨(R u126 Z3303 126),(R Z6941 u40 40),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z606,Z4667,Z606,Z606⟩,⟨Z1487,(R (R Z5654 u100 100) u107 107),Z1487,Z1487⟩,⟨Z2503,(R Z6565 u28 28),Z2503,Z2503⟩,⟨Z3566,Z7194,Z3566,Z3566⟩⟩,⟨⟨Z768,(R Z5200 u90 90),Z768,Z768⟩,⟨Z1706,(R Z5769 u106 106),Z1706,Z1706⟩,⟨(R u20 Z2676 20),(R Z6733 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3783,(R Z7491 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4203,(R Z7696 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R Z5356 u90 90) u100 100),Z1032,Z1032⟩,⟨Z1966,Z6072,Z1966,Z1966⟩,⟨(R u121 Z2964 121),(R Z6856 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4483 u100 100),(R Z7798 u40 40),(R u71 Z368 71)⟩,⟨Z1182,(R Z5554 u107 107),Z1182,Z1182⟩,⟨Z2295,(R Z6364 u28 28),Z2295,Z2295⟩,⟨Z3352,(R (R Z6998 u28 28) u47 47),Z3352,Z3352⟩⟩,⟨⟨Z651,(R Z4944 u90 90),Z651,Z651⟩,⟨Z1555,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1555,Z1555⟩,⟨Z2576,Z6616,Z2576,Z2576⟩,⟨Z3615,(R (R Z7252 u28 28) u40 40),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z797 76),Z5240,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1763 u106 106),(R Z5802 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2732,(R (R Z6761 u47 47) u68 68),Z2732,Z2732⟩,⟨Z3830,(R (R Z7526 u28 28) u40 40),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4267 u90 90) u100 100),(R Z7725 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5377 u90 90) u106 106),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z6149 u40 40),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3106,(R Z6879 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z436,Z4547,(R Z7827 u47 47),Z436⟩,⟨(R u57 Z1242 57),(R Z5591 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2384 126),Z6428,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,Z7096,Z3417,Z3417⟩⟩,⟨⟨Z687,(R Z4987 u117 117),Z687,Z687⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5712 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2612,(R Z6656 u40 40),Z2612,Z2612⟩,⟨Z3671,(R Z7287 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z843 65),(R Z5264 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z5848 u117 117),Z1821,Z1821⟩,⟨(R u62 Z2792 62),(R (R Z6790 u47 47) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3868,Z7562,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3931,(R Z7607 u40 40),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),Z5292,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1895,(R Z5996 u68 68),Z1895,Z1895⟩,⟨(R u56 Z2885 56),(R Z6814 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4387 u107 107),(R Z7752 u28 28),(R u7 Z306 7)⟩,⟨Z1123,(R Z5406 u90 90),Z1123,Z1123⟩,⟨(R u57 Z2093 57),Z6252,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3202 126),Z6906,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4623,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,Z5626,Z1447,Z1447⟩,⟨Z2486,Z6512,Z2486,Z2486⟩,⟨Z3510,(R Z7155 u47 47),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z736 71),(R Z5032 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R (R Z5753 u106 106) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,(R Z6717 u68 68),Z2661,Z2661⟩,⟨Z3756,Z7436,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4091,(R (R Z7647 u28 28) u40 40),(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R (R Z5342 u90 90) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1951,(R Z6028 u68 68),Z1951,Z1951⟩,⟨(R u121 Z2952 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4434 u107 107),(R Z7771 u40 40),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5525 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R Z6312 u28 28),Z2243,Z2243⟩,⟨Z3318,Z6964,Z3318,Z3318⟩⟩,⟨⟨Z623,Z4703,Z623,Z623⟩,⟨Z1497,(R Z5661 u100 100),Z1497,Z1497⟩,⟨Z2507,Z6580,Z2507,Z2507⟩,⟨Z3572,Z7200,Z3572,Z3572⟩⟩,⟨⟨(R Z779 u12 12),(R Z5206 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1723,(R (R Z5775 u106 106) u117 117),Z1723,Z1723⟩,⟨(R u20 Z2681 20),(R (R Z6743 u40 40) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3789,Z7499,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4218 u107 107),Z7703,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5361 u90 90) u100 100),Z1049,Z1049⟩,⟨Z1972,(R Z6081 u40 40),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6860 u47 47) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4494 u100 100),(R Z7803 u40 40),(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5562 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6380,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3373,Z7009,Z3373,Z3373⟩⟩,⟨⟨Z657,Z4966,Z657,Z657⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5687 u100 100),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2585,Z6628,Z2585,Z2585⟩,⟨Z3619,(R Z7262 u47 47),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5248 u100 100) u106 106),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1770,Z5817,Z1770,Z1770⟩,⟨(R Z2743 u61 61),(R Z6772 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3837,(R Z7530 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4278 u90 90) u107 107),Z7729,Z269⟩,⟨(R Z1100 u30 30),(R (R Z5383 u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),Z6172,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3116,Z6886,Z3116,Z3116⟩⟩,⟨⟨Z460,(R Z4562 u106 106),(R Z7845 u40 40),Z460⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5598 u106 106),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2429,Z6445,Z2429,Z2429⟩,⟨Z3427,(R Z7104 u47 47),Z3427,Z3427⟩⟩,⟨⟨Z695,(R Z4996 u100 100),Z695,Z695⟩,⟨Z1637,(R Z5718 u107 107),Z1637,Z1637⟩,⟨Z2632,(R (R Z6677 u40 40) u47 47),Z2632,Z2632⟩,⟨Z3677,Z7313,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),(R Z5270 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,Z5878,Z1828,Z1828⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6796 u28 28) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3876,(R Z7583 u40 40),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R Z7590 u28 28),(R u1 Z6 1)⟩,⟨Z864,(R Z5277 u107 107),Z864,Z864⟩,⟨(R Z1839 u40 40),(R Z5954 u68 68),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6801 u40 40) u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z290,(R Z4294 u90 90),(R (R Z7738 u28 28) u47 47),Z290⟩,⟨Z1106,(R Z5390 u90 90),Z1106,Z1106⟩,⟨Z2071,Z6192,Z2071,Z2071⟩,⟨Z3121,(R Z6891 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4575 u106 106) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5608 u106 106) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2451 u127 127),Z6464,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3447,Z7124,Z3447,Z3447⟩⟩,⟨⟨Z702,(R Z5008 u117 117),Z702,Z702⟩,⟨Z1644,Z5725,Z1644,Z1644⟩,⟨Z2643,(R Z6688 u40 40),Z2643,Z2643⟩,⟨Z3713,Z7370,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4059 u90 90),Z7616,(R u65 Z30 65)⟩,⟨(R u27 (R u20 Z919 20) 27),Z5301,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1908,(R Z6006 u68 68),Z1908,Z1908⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z6829 u28 28) u68 68),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4402,(R (R Z7759 u28 28) u40 40),(R u71 Z320 71)⟩,⟨Z1128,(R Z5511 u106 106),Z1128,Z1128⟩,⟨Z2145,Z6268,Z2145,Z2145⟩,⟨(R u126 Z3209 126),Z6923,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4636 u117 117),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5633,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2491,Z6532,Z2491,Z2491⟩,⟨Z3524,Z7168,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R Z5043 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R (R Z5759 u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R Z6724 u68 68),Z2666,Z2666⟩,⟨Z3763,(R (R Z7450 u28 28) u47 47),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R Z7688 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z982 20),(R Z5347 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1956,Z6040,Z1956,Z1956⟩,⟨(R u121 Z2957 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4450,(R Z7779 u47 47),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5535,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,Z6328,Z2250,Z2250⟩,⟨Z3325,(R Z6982 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z632,Z4929,Z632,Z632⟩,⟨(R u126 Z1536 126),(R (R Z5667 u100 100) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),Z6593,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z7222 u40 40),Z3591,Z3591⟩⟩,⟨⟨(R Z784 u12 12),Z5228,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1735,(R Z5791 u107 107),Z1735,Z1735⟩,⟨Z2694,(R Z6750 u68 68),Z2694,Z2694⟩,⟨Z3808,Z7515,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4235,Z7710,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5368 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z6108,Z1977,Z1977⟩,⟨Z3071,(R Z6867 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4519 u107 107),(R Z7812 u47 47),(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5573 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2339,Z6408,Z2339,Z2339⟩,⟨Z3382,(R Z7027 u40 40),Z3382,Z3382⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4973,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5696 u100 100),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2598,Z6638,Z2598,Z2598⟩,⟨Z3645,Z7270,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),(R Z5253 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,Z5826,Z1803,Z1803⟩,⟨(R u62 Z2780 62),(R Z6782 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3859,(R Z7547 u40 40),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R (R Z7594 u28 28) u47 47),(R u1 Z17 1)⟩,⟨(R u20 Z877 20),(R (R Z5281 u107 107) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1874,(R Z5972 u68 68),Z1874,Z1874⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6807 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z294,(R Z4305 u90 90),(R (R Z7743 u28 28) u40 40),Z294⟩,⟨Z1113,(R Z5395 u90 90),Z1113,Z1113⟩,⟨(R Z2080 u120 120),Z6212,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6895,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4594 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u27 Z1355 27),(R (R Z5613 u106 106) u117 117),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R Z6484 u47 47),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3455,(R (R Z7134 u28 28) u47 47),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z707 7),(R Z5022 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1653,Z5730,Z1653,Z1653⟩,⟨Z2647,(R Z6705 u47 47),Z2647,Z2647⟩,⟨Z3722,Z7398,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4075 u100 100),(R Z7627 u47 47),(R u65 Z34 65)⟩,⟨Z956,(R (R Z5328 u90 90) u100 100),Z956,Z956⟩,⟨(R Z1922 u117 117),(R Z6014 u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6833 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4407 u117 117),(R (R Z7763 u28 28) u47 47),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5515,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u46 46),(R Z6284 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R Z6929 u47 47),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4658 u117 117),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1481,(R Z5643 u117 117),Z1481,Z1481⟩,⟨Z2500,(R Z6548 u28 28),Z2500,Z2500⟩,⟨Z3534,(R Z7185 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z754,(R (R Z5196 u90 90) u100 100),Z754,Z754⟩,⟨(R u65 Z1701 65),(R (R Z5764 u106 106) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2672 56),(R (R Z6728 u47 47) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3778,(R Z7469 u40 40),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,Z4198,(R Z7693 u28 28),Z88⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5353 u90 90) u100 100) u106 106),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1962,Z6056,Z1962,Z1962⟩,⟨(R u121 Z2961 121),(R Z6852 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4470 u100 100),(R Z7791 u47 47),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5546 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z6352,Z2259,Z2259⟩,⟨Z3339,(R Z6992 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z647,(R Z4939 u90 90),Z647,Z647⟩,⟨(R Z1547 u90 90),(R (R Z5673 u100 100) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2560,Z6604,Z2560,Z2560⟩,⟨Z3596,(R Z7243 u40 40),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z790 76),(R Z5237 u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5797 u107 107),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2723,(R Z6757 u68 68),Z2723,Z2723⟩,⟨Z3827,(R Z7522 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4259 u90 90),Z7716,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z5374 u90 90) u106 106),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z6136,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3102,(R (R (R Z6875 u40 40) u47 47) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z428 65),Z4535,(R (R Z7824 u40 40) u47 47),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5588 u100 100) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2346,Z6416,Z2346,Z2346⟩,⟨Z3388,(R Z7090 u40 40),Z3388,Z3388⟩⟩,⟨⟨Z684,Z4984,Z684,Z684⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5709 u106 106),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2608,Z6648,Z2608,Z2608⟩,⟨Z3663,(R Z7283 u40 40),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z828 1),Z5261,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5839 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6787 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3863,(R (R Z7558 u40 40) u47 47),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3911 u90 90),(R Z7602 u47 47),(R u65 Z21 65)⟩,⟨Z909,Z5287,Z909,Z909⟩,⟨Z1888,(R Z5984 u68 68),Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6811 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z298,(R Z4375 u100 100),(R (R Z7749 u28 28) u40 40),Z298⟩,⟨Z1118,(R Z5401 u90 90),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z6240,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3199 126),Z6899,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4607 u107 107) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z5621 u107 107) u117 117),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2481,Z6500,Z2481,Z2481⟩,⟨Z3470,(R Z7149 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),Z5029,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,Z5741,Z1657,Z1657⟩,⟨Z2658,(R Z6714 u68 68),Z2658,Z2658⟩,⟨Z3738,Z7415,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4083 u106 106),(R Z7631 u47 47),(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5336 u90 90) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z6020 u47 47) u68 68),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2949 121),(R Z6837 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4423 u100 100),(R (R Z7767 u28 28) u47 47),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z5522 u100 100) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2212 u47 47) u59 59),Z6300,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨(R u126 Z3306 126),(R Z6949 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z609,(R Z4679 u117 117),Z609,Z609⟩,⟨Z1490,(R Z5657 u100 100),Z1490,Z1490⟩,⟨Z2504,(R Z6568 u28 28),Z2504,Z2504⟩,⟨Z3568,Z7195,Z3568,Z3568⟩⟩,⟨⟨Z773,(R Z5201 u90 90),Z773,Z773⟩,⟨Z1712,(R (R Z5770 u106 106) u117 117),Z1712,Z1712⟩,⟨(R u56 Z2677 56),(R Z6735 u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3784,Z7494,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4206 u100 100),Z7698,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5357 u90 90) u100 100),Z1044,Z1044⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6857 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4486 u100 100),Z7799,(R u71 Z369 71)⟩,⟨(R u20 Z1193 20),(R (R Z5555 u107 107) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2313,Z6368,Z2313,Z2313⟩,⟨Z3353,(R Z7000 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z652,(R Z4946 u90 90),Z652,Z652⟩,⟨(R u63 Z1557 63),(R (R Z5678 u100 100) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2581,(R Z6620 u47 47),Z2581,Z2581⟩,⟨Z3616,(R (R Z7254 u28 28) u47 47),Z3616,Z3616⟩⟩,⟨⟨Z798,Z5241,Z798,Z798⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5803 u107 107) u117 117),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2735,(R Z6762 u68 68),Z2735,Z2735⟩,⟨Z3832,(R Z7527 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z247,(R Z4271 u90 90),(R Z7726 u40 40),Z247⟩,⟨Z1088,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z6152 u40 40),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3107,(R Z6880 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z440,(R (R Z4554 u106 106) u107 107),Z7828,Z440⟩,⟨(R u57 Z1244 57),(R Z5592 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2388 126),(R Z6432 u40 40),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R Z7097 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z689,(R Z4991 u100 100),Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5713 u106 106) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6664 u47 47),Z2613,Z2613⟩,⟨Z3672,Z7300,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z845 65),Z5266,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5853 u117 117),Z1822,Z1822⟩,⟨(R u126 Z2815 126),(R Z6793 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3873,(R Z7568 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3935 u106 106),Z7608,(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5293,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,(R Z5998 u68 68),Z1897,Z1897⟩,⟨(R u56 Z2891 56),(R Z6816 u68 68),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4390,(R Z7753 u28 28),(R u7 Z316 7)⟩,⟨Z1124,(R (R Z5408 u90 90) u117 117),Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z6256 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),Z6909,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4627,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,Z5627,Z1461,Z1461⟩,⟨Z2487,(R Z6516 u40 40),Z2487,Z2487⟩,⟨Z3512,(R Z7163 u40 40),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z739 71),Z5034,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R (R Z5754 u106 106) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2662,(R Z6718 u68 68),Z2662,Z2662⟩,⟨Z3758,Z7437,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R Z7651 u28 28),(R u1 Z44 1)⟩,⟨(R u20 Z974 20),(R (R Z5343 u90 90) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1952,Z6030,Z1952,Z1952⟩,⟨(R u121 Z2953 121),(R (R (R Z6843 u28 28) u40 40) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4435 u107 107),Z7772,(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5526 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,Z6316,Z2244,Z2244⟩,⟨Z3319,(R Z6968 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4715 u117 117),Z625,Z625⟩,⟨Z1498,(R (R (R Z5663 u100 100) u106 106) u107 107),Z1498,Z1498⟩,⟨(R u57 Z2509 57),(R Z6581 u40 40),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7210 u40 40),Z3574,Z3574⟩⟩,⟨⟨(R Z780 u12 12),Z5222,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1724,(R Z5777 u106 106),Z1724,Z1724⟩,⟨(R u56 Z2683 56),(R Z6744 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3801,(R Z7502 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4223,Z7705,(R u20 Z157 20)⟩,⟨Z1051,(R (R Z5363 u90 90) u106 106),Z1051,Z1051⟩,⟨Z1973,(R Z6084 u40 40),Z1973,Z1973⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6861 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4499 u100 100) u117 117),(R Z7808 u40 40),(R u1 Z392 1)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5566,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6384 u40 40),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,Z7014,Z3375,Z3375⟩⟩,⟨⟨Z663,(R Z4967 u100 100),Z663,Z663⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z5688 u100 100),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2586,Z6632,Z2586,Z2586⟩,⟨Z3620,Z7266,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5249 u100 100) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1771,Z5818,Z1771,Z1771⟩,⟨(R Z2744 u61 61),(R Z6773 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3839,(R Z7534 u40 40),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4279 u90 90) u107 107),(R Z7733 u28 28),Z270⟩,⟨(R Z1101 u30 30),(R (R Z5384 u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),Z6176,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3117,Z6887,Z3117,Z3117⟩⟩,⟨⟨(R Z461 u12 12),(R Z4566 u106 106),(R (R Z7846 u40 40) u47 47),(R Z461 u12 12)⟩,⟨(R u121 Z1279 121),Z5601,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2431,Z6448,Z2431,Z2431⟩,⟨Z3441,Z7105,Z3441,Z3441⟩⟩,⟨⟨Z696,(R Z4997 u100 100),Z696,Z696⟩,⟨Z1638,(R Z5719 u107 107),Z1638,Z1638⟩,⟨(R Z2634 u59 59),(R (R Z6680 u40 40) u47 47),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3707,(R Z7322 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z853 65),(R Z5271 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,Z5898,Z1832,Z1832⟩,⟨Z2825,(R Z6797 u68 68),Z2825,Z2825⟩,⟨Z3877,Z7584,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7591 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z866 20),(R Z5278 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1844 u40 40),(R Z5956 u68 68),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6802 u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z291,(R Z4295 u90 90),(R Z7739 u28 28),Z291⟩,⟨Z1107,(R Z5391 u90 90),Z1107,Z1107⟩,⟨(R (R Z2077 u100 100) u120 120),Z6200,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3123,Z6892,Z3123,Z3123⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4582 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1312 u28 28),(R Z5609 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6468,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3451,Z7126,Z3451,Z3451⟩⟩,⟨⟨Z703,(R Z5015 u106 106),Z703,Z703⟩,⟨Z1649,Z5726,Z1649,Z1649⟩,⟨Z2644,Z6694,Z2644,Z2644⟩,⟨Z3715,Z7379,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4067,(R Z7623 u40 40),(R u65 Z31 65)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z5303 u117 117),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1919,(R Z6008 u68 68),Z1919,Z1919⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6830 u68 68),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4403,(R (R (R Z7760 u28 28) u40 40) u47 47),(R u71 Z321 71)⟩,⟨Z1129,(R Z5512 u107 107),Z1129,Z1129⟩,⟨Z2151,Z6272,Z2151,Z2151⟩,⟨(R u126 Z3210 126),Z6925,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4643,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5634 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2495,(R Z6536 u28 28),Z2495,Z2495⟩,⟨Z3527,(R Z7170 u47 47),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z748 71),(R Z5047 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5761 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2667 56),(R Z6725 u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3764,(R Z7451 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R Z7689 u28 28),(R u65 Z69 65)⟩,⟨(R u20 Z983 20),(R (R Z5348 u90 90) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1957,Z6044,Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z6848 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4451,(R Z7787 u40 40),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z5538 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,(R Z6332 u40 40),Z2253,Z2253⟩,⟨Z3333,Z6985,Z3333,Z3333⟩⟩,⟨⟨Z635,Z4930,Z635,Z635⟩,⟨(R u126 Z1541 126),(R (R (R Z5668 u100 100) u106 106) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z6596,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z7223,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z785 76),(R Z5231 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1744,(R (R Z5792 u107 107) u117 117),Z1744,Z1744⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6751 u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3809,(R Z7517 u40 40),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4238 u117 117),(R Z7713 u40 40),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5369 u90 90) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1990 7),Z6120,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3092 u59 59) u64 64),(R (R Z6869 u40 40) u68 68),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4523,Z7813,(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5577 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2342,(R Z6409 u28 28),Z2342,Z2342⟩,⟨Z3384,(R Z7063 u40 40),Z3384,Z3384⟩⟩,⟨⟨Z680,(R Z4975 u117 117),Z680,Z680⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5698 u100 100) u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2599,Z6640,Z2599,Z2599⟩,⟨Z3651,(R Z7273 u40 40),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5254 u100 100) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5828 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 Z2781 62),(R Z6784 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3860,Z7548,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R Z7595 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z879 20),(R Z5283 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1876,(R Z5976 u68 68),Z1876,Z1876⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6808 u28 28) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z295,(R Z4307 u90 90),(R Z7744 u28 28),Z295⟩,⟨Z1114,(R Z5397 u90 90),Z1114,Z1114⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6224 u47 47),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3195 126),(R Z6896 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4595 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u27 Z1358 27),(R Z5615 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6488,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3456,(R Z7135 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),(R Z5023 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1654,Z5732,Z1654,Z1654⟩,⟨Z2648,(R Z6708 u47 47),Z2648,Z2648⟩,⟨Z3733,Z7400,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4078,Z7628,(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5332 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1923 u117 117),(R Z6016 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2946 57),(R (R Z6834 u40 40) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4408 u117 117),(R Z7764 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5516,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2162 u46 46),Z6289,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6931,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z4659 u117 117),Z599,Z599⟩,⟨Z1484,(R Z5648 u117 117),Z1484,Z1484⟩,⟨Z2501,(R (R Z6552 u28 28) u40 40),Z2501,Z2501⟩,⟨Z3563,Z7189,Z3563,Z3563⟩⟩,⟨⟨Z758,(R Z5197 u90 90),Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5766 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6729 u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3780,(R (R Z7480 u40 40) u47 47),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4199,(R (R Z7694 u28 28) u47 47),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1963,Z6060,Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R (R Z6853 u47 47) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4474 u100 100) u106 106),(R Z7794 u47 47),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5547 u106 106) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2287 76),Z6356,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3341,(R Z6994 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z649,(R (R Z4942 u90 90) u106 106),Z649,Z649⟩,⟨Z1553,(R (R Z5674 u100 100) u107 107),Z1553,Z1553⟩,⟨Z2563,(R Z6610 u40 40),Z2563,Z2563⟩,⟨Z3613,Z7244,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z795 76),(R Z5238 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1761 u100 100),(R (R Z5798 u107 107) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2725,(R (R Z6759 u40 40) u68 68),Z2725,Z2725⟩,⟨Z3828,(R Z7523 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4263 u90 90),(R Z7723 u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z5375 u90 90) u106 106),Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z6144,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3103,(R (R Z6876 u40 40) u68 68),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z430 65),(R Z4537 u117 117),(R Z7825 u40 40),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5589 u100 100) u107 107),Z1235,Z1235⟩,⟨(R u126 Z2377 126),Z6422,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7091,Z3390,Z3390⟩⟩,⟨⟨Z685,Z4985,Z685,Z685⟩,⟨Z1606,(R Z5710 u106 106),Z1606,Z1606⟩,⟨Z2610,Z6652,Z2610,Z2610⟩,⟨Z3668,(R (R Z7284 u40 40) u47 47),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z830 1),Z5262,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1817 u107 107),Z5841,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2789 62),(R (R Z6788 u40 40) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3864,(R Z7559 u40 40),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3919,Z7603,(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5288 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z5988 u68 68),Z1893,Z1893⟩,⟨(R u56 Z2879 56),(R Z6812 u68 68),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4379,(R Z7750 u28 28),(R u7 Z304 7)⟩,⟨Z1119,(R Z5403 u90 90),Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z6244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3200 126),Z6900,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4614 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1439 76),(R Z5623 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2482,Z6504,Z2482,Z2482⟩,⟨Z3471,(R Z7153 u40 40),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),Z5030,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R Z5743 u117 117),Z1658,Z1658⟩,⟨Z2659,(R Z6715 u68 68),Z2659,Z2659⟩,⟨Z3739,Z7416,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4086 u107 107),Z7632,(R u1 Z40 1)⟩,⟨(R Z969 u91 91),(R (R Z5340 u90 90) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1949 u46 46),(R Z6022 u68 68),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2950 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4427,(R Z7768 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2213 u59 59),Z6304,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6960,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z620,Z4687,Z620,Z620⟩,⟨Z1495,(R Z5658 u100 100),Z1495,Z1495⟩,⟨Z2505,Z6572,Z2505,Z2505⟩,⟨Z3569,(R Z7197 u40 40),Z3569,Z3569⟩⟩,⟨⟨Z774,(R Z5202 u90 90),Z774,Z774⟩,⟨Z1714,(R Z5772 u106 106),Z1714,Z1714⟩,⟨(R u56 Z2678 56),(R Z6737 u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3786,(R Z7496 u40 40),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4214 u106 106),Z7701,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z5358 u90 90) u100 100),Z1046,Z1046⟩,⟨Z1969,Z6076,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6858 u40 40) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4487 u100 100),(R Z7800 u47 47),(R u71 Z370 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5559,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6374,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3359,Z7002,Z3359,Z3359⟩⟩,⟨⟨Z653,(R Z4947 u90 90),Z653,Z653⟩,⟨(R u27 Z1558 27),(R Z5681 u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2582,Z6622,Z2582,Z2582⟩,⟨Z3617,(R Z7255 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z799,Z5242,Z799,Z799⟩,⟨Z1765,(R (R Z5807 u107 107) u117 117),Z1765,Z1765⟩,⟨(R Z2740 u61 61),(R Z6764 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3833,(R (R Z7528 u28 28) u47 47),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4274 u90 90) u106 106),(R Z7727 u47 47),Z267⟩,⟨(R Z1097 u30 30),(R (R Z5380 u90 90) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),(R Z6160 u47 47),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3114,(R (R Z6881 u47 47) u68 68),Z3114,Z3114⟩⟩,⟨⟨Z450,(R (R Z4555 u106 106) u107 107),(R (R Z7843 u40 40) u47 47),Z450⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5593 u100 100),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u126 Z2390 126),(R Z6440 u47 47),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z7102 u40 40),Z3424,Z3424⟩⟩,⟨⟨Z692,(R (R Z4993 u100 100) u107 107),Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5715 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z6672,Z2619,Z2619⟩,⟨Z3674,(R Z7302 u40 40),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5268 u106 106) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,(R Z5858 u117 117),Z1826,Z1826⟩,⟨(R u126 Z2816 126),(R Z6794 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3874,(R Z7578 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3939 u107 107),(R Z7609 u47 47),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z5294 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1898,(R Z6000 u68 68),Z1898,Z1898⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6818 u68 68),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4391,(R (R Z7754 u28 28) u40 40),(R u7 Z317 7)⟩,⟨Z1125,(R (R Z5413 u90 90) u117 117),Z1125,Z1125⟩,⟨(R u121 Z2126 121),Z6260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z6912 u40 40),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4630,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1464,(R Z5628 u117 117),Z1464,Z1464⟩,⟨Z2488,(R Z6524 u47 47),Z2488,Z2488⟩,⟨Z3519,(R (R Z7164 u40 40) u47 47),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R (R Z5755 u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,(R Z6719 u68 68),Z2663,Z2663⟩,⟨Z3759,Z7442,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R Z7662 u40 40),(R u1 Z45 1)⟩,⟨(R u20 Z976 20),(R Z5344 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1953,Z6032,Z1953,Z1953⟩,⟨(R u121 Z2954 121),(R (R Z6844 u28 28) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,Z4439,(R Z7773 u47 47),Z334⟩,⟨(R u71 Z1161 71),(R Z5527 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z6318,Z2245,Z2245⟩,⟨Z3320,Z6969,Z3320,Z3320⟩⟩,⟨⟨Z628,(R Z4716 u117 117),Z628,Z628⟩,⟨Z1499,(R (R Z5664 u100 100) u106 106),Z1499,Z1499⟩,⟨(R u57 Z2512 57),(R Z6584 u40 40),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z7217 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z781 u12 12),(R Z5223 u100 100),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1726,(R (R Z5779 u106 106) u117 117),Z1726,Z1726⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6745 u47 47) u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3803,(R Z7512 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4227,(R Z7707 u40 40),(R u20 Z160 20)⟩,⟨Z1054,(R Z5365 u90 90),Z1054,Z1054⟩,⟨Z1974,(R Z6092 u47 47),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6864 u40 40) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4506 u100 100),(R (R Z7809 u40 40) u47 47),(R u1 Z398 1)⟩,⟨Z1210,Z5567,Z1210,Z1210⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6392 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3376,Z7018,Z3376,Z3376⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4969 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1581,(R (R Z5689 u100 100) u117 117),Z1581,Z1581⟩,⟨Z2589,(R Z6633 u40 40),Z2589,Z2589⟩,⟨Z3632,(R Z7267 u40 40),Z3632,Z3632⟩⟩,⟨⟨Z808,(R Z5250 u100 100),Z808,Z808⟩,⟨Z1773,(R Z5819 u117 117),Z1773,Z1773⟩,⟨Z2772,(R (R Z6774 u40 40) u68 68),Z2772,Z2772⟩,⟨Z3840,Z7537,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z272,(R Z4283 u90 90),(R Z7734 u28 28),Z272⟩,⟨(R Z1102 u30 30),(R (R Z5385 u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),Z6180,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3118,Z6888,Z3118,Z3118⟩⟩,⟨⟨(R Z462 u12 12),(R Z4570 u106 106),(R (R Z7847 u40 40) u47 47),(R Z462 u12 12)⟩,⟨(R u121 Z1280 121),Z5602,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6452,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3443,(R Z7115 u47 47),Z3443,Z3443⟩⟩,⟨⟨Z699,(R (R Z4998 u100 100) u117 117),Z699,Z699⟩,⟨Z1639,(R Z5720 u107 107),Z1639,Z1639⟩,⟨(R Z2635 u59 59),(R Z6682 u40 40),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3708,Z7325,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z854 65),(R Z5272 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z5910,Z1833,Z1833⟩,⟨(R u56 Z2826 56),(R Z6798 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3878,Z7586,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R (R Z7592 u28 28) u40 40),(R u1 Z15 1)⟩,⟨(R u20 Z868 20),(R Z5279 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1871,(R Z5964 u68 68),Z1871,Z1871⟩,⟨(R u63 Z2836 63),(R Z6804 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z292,(R (R Z4298 u90 90) u117 117),(R Z7740 u28 28),Z292⟩,⟨Z1108,(R Z5392 u90 90),Z1108,Z1108⟩,⟨(R Z2078 u100 100),Z6202,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6893,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R Z4583 u106 106),Z493,Z493⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5610 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6472,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3452,(R Z7130 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z704,(R Z5016 u106 106),Z704,Z704⟩,⟨Z1650,Z5727,Z1650,Z1650⟩,⟨Z2645,(R Z6702 u47 47),Z2645,Z2645⟩,⟨Z3716,Z7387,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4071,(R (R Z7624 u40 40) u47 47),(R u65 Z32 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z5308 u117 117),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R Z1920 u117 117),(R (R Z6010 u40 40) u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2935 57),(R Z6831 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4405 u117 117),(R (R Z7761 u28 28) u40 40),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5513,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u46 46),(R Z6273 u40 40),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),Z6926,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4651,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1475,Z5636,Z1475,Z1475⟩,⟨Z2497,(R Z6538 u28 28),Z2497,Z2497⟩,⟨Z3528,Z7180,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z749 71),(R Z5052 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z5762 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2670 20),(R (R Z6726 u40 40) u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3775,Z7454,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4190 u90 90),(R Z7690 u28 28),(R u65 Z70 65)⟩,⟨(R u20 Z986 20),(R Z5350 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1960,Z6048,Z1960,Z1960⟩,⟨(R u121 Z2959 121),(R Z6849 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4455 u117 117),(R (R Z7788 u40 40) u47 47),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5544 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z6340 u47 47),Z2254,Z2254⟩,⟨Z3335,(R Z6989 u47 47),Z3335,Z3335⟩⟩,⟨⟨Z644,Z4932,Z644,Z644⟩,⟨(R u126 Z1542 126),(R (R Z5670 u100 100) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),Z6600,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z7225,Z3594,Z3594⟩⟩,⟨⟨Z787,(R Z5235 u100 100),Z787,Z787⟩,⟨Z1757,(R Z5794 u107 107),Z1757,Z1757⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6753 u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3823,Z7518,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4239 u117 117),Z7714,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5371 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),Z6124,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z6870 u68 68),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4527,(R Z7815 u47 47),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),(R Z5582 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2344,(R Z6410 u28 28),Z2344,Z2344⟩,⟨Z3385,(R Z7077 u40 40),Z3385,Z3385⟩⟩,⟨⟨Z681,(R Z4979 u100 100),Z681,Z681⟩,⟨(R Z1603 u127 127),(R Z5700 u100 100),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2602,(R Z6644 u47 47),Z2602,Z2602⟩,⟨Z3656,(R Z7275 u47 47),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z825 1),(R Z5258 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1814 u100 100),(R Z5833 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6785 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3861,Z7550,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R Z7596 u28 28),(R u65 Z19 65)⟩,⟨Z882,Z5285,Z882,Z882⟩,⟨Z1879,(R Z5978 u68 68),Z1879,Z1879⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6809 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,Z4371,(R (R Z7745 u28 28) u47 47),Z296⟩,⟨Z1115,(R Z5398 u90 90),Z1115,Z1115⟩,⟨(R (R Z2082 u100 100) u120 120),Z6232,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3197 126),Z6897,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4602 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5617 u107 107),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),Z6492,(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3458,(R Z7147 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),(R Z5024 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1655,(R Z5734 u117 117),Z1655,Z1655⟩,⟨Z2649,Z6709,Z2649,Z2649⟩,⟨Z3735,Z7412,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4079,Z7629,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5333 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R (R Z6017 u47 47) u68 68),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z6835 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4415,(R Z7765 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5517 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6292,Z2198,Z2198⟩,⟨(R u126 Z3302 126),Z6939,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z605,Z4666,Z605,Z605⟩,⟨Z1485,(R (R Z5653 u100 100) u106 106),Z1485,Z1485⟩,⟨Z2502,(R (R Z6560 u28 28) u47 47),Z2502,Z2502⟩,⟨Z3564,Z7191,Z3564,Z3564⟩⟩,⟨⟨Z762,(R (R Z5198 u90 90) u106 106),Z762,Z762⟩,⟨(R u65 Z1704 65),(R Z5768 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2675 20),(R Z6731 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3782,Z7490,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4202,(R Z7695 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z5355 u90 90) u100 100),Z1023,Z1023⟩,⟨Z1965,Z6068,Z1965,Z1965⟩,⟨(R u121 Z2963 121),(R Z6854 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4478 u100 100) u107 107),Z7796,(R u71 Z364 71)⟩,⟨Z1177,(R Z5552 u107 107),Z1177,Z1177⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6360,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3351,(R (R Z6996 u28 28) u40 40),Z3351,Z3351⟩⟩,⟨⟨Z650,(R (R Z4943 u90 90) u107 107),Z650,Z650⟩,⟨(R u27 Z1554 27),(R (R Z5675 u100 100) u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2566,Z6614,Z2566,Z2566⟩,⟨Z3614,(R Z7245 u47 47),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z796 76),Z5239,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5800 u107 107),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2731,(R Z6760 u68 68),Z2731,Z2731⟩,⟨Z3829,(R Z7524 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4266 u90 90) u100 100),(R (R Z7724 u40 40) u47 47),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z5376 u90 90) u106 106),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z6148,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3105,(R (R Z6878 u47 47) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z431 65),(R Z4539 u117 117),(R Z7826 u40 40),(R u65 Z431 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5590 u100 100),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u126 Z2382 126),Z6424,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,(R Z7092 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z686,Z4986,Z686,Z686⟩,⟨Z1614,(R Z5711 u106 106),Z1614,Z1614⟩,⟨Z2611,(R Z6653 u40 40),Z2611,Z2611⟩,⟨Z3670,(R Z7285 u40 40),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),Z5263,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5843 u117 117),Z1820,Z1820⟩,⟨(R u62 Z2790 62),(R Z6789 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3866,(R Z7561 u47 47),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,Z7605,(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5290,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,(R (R Z5992 u28 28) u68 68),Z1894,Z1894⟩,⟨(R u56 Z2882 56),(R (R Z6813 u40 40) u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4383 u106 106),(R (R Z7751 u28 28) u47 47),(R u7 Z305 7)⟩,⟨Z1121,(R (R Z5404 u90 90) u117 117),Z1121,Z1121⟩,⟨(R u57 Z2091 57),Z6248,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3201 126),Z6904,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4615 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5625,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2485,Z6508,Z2485,Z2485⟩,⟨Z3472,Z7154,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R Z5748 u117 117),Z1659,Z1659⟩,⟨Z2660,(R Z6716 u68 68),Z2660,Z2660⟩,⟨Z3741,Z7421,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4087 u107 107),(R Z7633 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z971 20),(R Z5341 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6024 u68 68),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2951 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4431 u106 106),Z7769,(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5524 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z6308,Z2242,Z2242⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z621,(R Z4695 u117 117),Z621,Z621⟩,⟨Z1496,(R (R Z5659 u100 100) u117 117),Z1496,Z1496⟩,⟨Z2506,Z6576,Z2506,Z2506⟩,⟨Z3570,(R Z7199 u47 47),Z3570,Z3570⟩⟩,⟨⟨Z778,(R (R Z5204 u90 90) u117 117),Z778,Z778⟩,⟨Z1720,(R Z5774 u106 106),Z1720,Z1720⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R Z6738 u28 28) u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3787,Z7497,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4215 u106 106),(R Z7702 u47 47),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1047,Z1047⟩,⟨Z1971,Z6080,Z1971,Z1971⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6859 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R Z4490 u100 100),Z7801,Z387⟩,⟨(R u56 Z1197 56),Z5561,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6376,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3372,(R Z7006 u47 47),Z3372,Z3372⟩⟩,⟨⟨Z654,(R (R Z4948 u90 90) u117 117),Z654,Z654⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R Z5683 u100 100) u117 117),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2584,Z6624,Z2584,Z2584⟩,⟨Z3618,(R Z7256 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z800,(R Z5243 u117 117),Z800,Z800⟩,⟨Z1767,(R (R Z5812 u107 107) u117 117),Z1767,Z1767⟩,⟨(R Z2741 u61 61),(R Z6768 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3835,(R Z7529 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4275 u90 90) u106 106),Z7728,Z268⟩,⟨(R Z1098 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),Z6168,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3115,Z6884,Z3115,Z3115⟩⟩,⟨⟨Z459,(R Z4559 u106 106),(R Z7844 u40 40),Z459⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5594 u100 100) u117 117),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u126 Z2394 126),Z6444,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,Z7103,Z3425,Z3425⟩⟩,⟨⟨Z693,(R Z4994 u100 100),Z693,Z693⟩,⟨Z1633,(R Z5717 u107 107),Z1633,Z1633⟩,⟨Z2625,(R Z6676 u40 40),Z2625,Z2625⟩,⟨Z3675,(R Z7304 u47 47),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),(R Z5269 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R Z5864 u117 117),Z1827,Z1827⟩,⟨(R u126 Z2818 126),(R Z6795 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3875,Z7581,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R Z7613 u40 40),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5296,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1899,(R Z6002 u68 68),Z1899,Z1899⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6823 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4392,(R (R Z7756 u28 28) u47 47),(R u71 Z318 71)⟩,⟨Z1126,(R Z5509 u100 100),Z1126,Z1126⟩,⟨(R u121 Z2128 121),Z6264,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),Z6915,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4631,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5630,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2489,Z6528,Z2489,Z2489⟩,⟨Z3521,(R Z7165 u40 40),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R (R Z5756 u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,(R Z6720 u68 68),Z2664,Z2664⟩,⟨Z3760,(R Z7446 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,(R Z7678 u40 40),(R u65 Z66 65)⟩,⟨(R u20 Z977 20),(R Z5345 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1954,Z6036,Z1954,Z1954⟩,⟨(R u121 Z2955 121),(R (R (R Z6845 u28 28) u47 47) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4442,(R Z7777 u40 40),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z5528 u100 100) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,Z6320,Z2247,Z2247⟩,⟨Z3321,(R Z6972 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z629,Z4924,Z629,Z629⟩,⟨(R u126 Z1530 126),(R (R Z5665 u100 100) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2518 57),Z6588,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7219,Z3579,Z3579⟩⟩,⟨⟨Z782,(R Z5225 u106 106),Z782,Z782⟩,⟨Z1729,(R (R Z5784 u106 106) u117 117),Z1729,Z1729⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6746 u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3805,Z7513,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4231,Z7708,(R Z163 u12 12)⟩,⟨Z1060,(R Z5366 u90 90),Z1060,Z1060⟩,⟨Z1975,Z6100,Z1975,Z1975⟩,⟨(R u121 Z3046 121),(R Z6865 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4514 u106 106),(R Z7810 u40 40),(R u65 Z415 65)⟩,⟨Z1222,(R Z5568 u117 117),Z1222,Z1222⟩,⟨Z2330,Z6400,Z2330,Z2330⟩,⟨Z3378,Z7020,Z3378,Z3378⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4971,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1582,(R Z5691 u100 100),Z1582,Z1582⟩,⟨Z2590,(R Z6634 u40 40),Z2590,Z2590⟩,⟨Z3642,Z7268,Z3642,Z3642⟩⟩,⟨⟨Z811,(R Z5251 u100 100),Z811,Z811⟩,⟨Z1788,Z5821,Z1788,Z1788⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6779 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3854,(R Z7541 u40 40),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z287,(R Z4286 u90 90),(R (R Z7736 u28 28) u40 40),Z287⟩,⟨Z1103,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1103,Z1103⟩,⟨Z2024,Z6184,Z2024,Z2024⟩,⟨Z3119,Z6889,Z3119,Z3119⟩⟩,⟨⟨(R Z463 u12 12),(R Z4571 u106 106),(R Z7849 u47 47),(R Z463 u12 12)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5603,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2449 u107 107),(R Z6456 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3445,(R Z7118 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z700,Z5006,Z700,Z700⟩,⟨Z1640,(R (R Z5721 u107 107) u117 117),Z1640,Z1640⟩,⟨(R Z2638 u59 59),(R Z6684 u40 40),(R Z2638 u59 59),(R Z2638 u59 59)⟩,⟨Z3710,Z7337,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5273 u106 106) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z5930,Z1834,Z1834⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6799 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3879,(R Z7588 u28 28),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33579 ok33579)
