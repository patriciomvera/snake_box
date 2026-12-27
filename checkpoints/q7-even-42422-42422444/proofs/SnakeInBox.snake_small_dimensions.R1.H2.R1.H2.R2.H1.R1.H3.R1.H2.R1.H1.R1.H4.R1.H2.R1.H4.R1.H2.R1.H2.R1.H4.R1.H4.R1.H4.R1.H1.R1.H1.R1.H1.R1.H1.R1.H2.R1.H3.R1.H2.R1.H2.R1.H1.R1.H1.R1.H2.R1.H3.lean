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
private def s20957 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125351439925334) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622602) (lf 15570960568) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14966964382) (lf 126452897726536)) (node (node (lf 81000834017446539126980612) (lf 1130491477332590612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 864788446912544912) (lf 974947) (lf 819749693805723692)) (node (node (lf 10256632915856606773254) (lf 1130514568285077542) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 864796144299327646) (lf 3293453) (lf 8053653556)) (node (node (lf 10671579287) (lf 127555697999884) (lf 10671579287) (lf 10671579287)) (lf 58829979607107) (lf 3440993) (lf 918836585679126586))) (node (node (node (lf 1335435) (lf 126450951569504) (lf 1335435) (lf 1335435)) (lf 1351104630041640972) (lf 1603345245796859940) (lf 126453166309478)) (node (node (lf 1302673) (lf 1130511268676403222) (lf 1302673) (lf 1302673)) (lf 1387172460461588500) (lf 1728691) (lf 837764094731173932)) (node (node (lf 1515669) (lf 1130507971886301232) (lf 1515669) (lf 1515669)) (lf 106115557171377) (lf 3293467) (lf 125351439925300)) (node (node (lf 106113677893777) (lf 127555698081814) (lf 106113677893777) (lf 106113677893777)) (lf 1062963875027697860) (lf 3441009) (lf 918839882871832640))) (node (node (node (lf 11074084997) (lf 1130488177992351752) (lf 11074084997) (lf 11074084997)) (lf 3288719403) (lf 9076870068535266394310) (lf 819740900531290140)) (node (node (lf 3288473613) (lf 138002669191194) (lf 3288473613) (lf 3288473613)) (lf 1531963) (lf 206716307161204) (lf 94565114232876)) (node (node (lf 6862900449933387776138) (lf 138002669486142) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 13624729795) (lf 3375413) (lf 918834384642572342)) (node (node (lf 3557072931) (lf 7305793446681575456800) (lf 3557072931) (lf 3557072931)) (lf 16040714439) (lf 3375485) (lf 1026926275271098432))) (node (node (node (lf 1122313) (lf 1130485979237498892) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 909419) (lf 8412634117704157593628)) (node (node (lf 1812111379) (lf 1130534359092019232) (lf 1812111379) (lf 1812111379)) (lf 12953559197) (lf 25636487230) (lf 918834384642424884)) (node (node (lf 720662262378037388) (lf 138004682899566) (lf 720662262378037388) (lf 720662262378037388)) (lf 15369543813) (lf 3522881) (lf 1026920777310273590)) (node (node (lf 3691372583) (lf 936856485773213734) (lf 3691372583) (lf 3691372583)) (lf 1558296054712647754) (lf 94567328989228) (lf 112156629221452)))) (node (node (node (node (lf 548883) (lf 125351037239386) (lf 548883) (lf 548883)) (node (lf 102816082649251) (lf 127557309071428) (lf 102816082649251) (lf 102816082649251)) (lf 6913040483) (lf 126453166162010)) (node (node (lf 112710479093893) (lf 1130512368053829652) (lf 112710479093893) (lf 112710479093893)) (lf 3691421747) (lf 811059) (lf 94564442865708)) (node (node (lf 819742003734659206) (lf 1130534359494672422) (lf 819742003734659206) (lf 819742003734659206)) (lf 1581121) (lf 3260687) (lf 6040502324)) (node (node (lf 14966579351) (lf 936838892378947604) (lf 14966579351) (lf 14966579351)) (lf 99740291233317385788735498) (lf 3391845) (lf 102261024571450))) (node (node (node (lf 1597603) (lf 125352379498596) (lf 1597603) (lf 1597603)) (lf 95119232770189) (lf 1062975421309026468) (lf 774704904257503260)) (node (node (lf 1433739) (lf 138003608682518) (lf 1433739) (lf 1433739)) (lf 11437512784544503578662) (lf 958517) (lf 837764096744439852)) (node (node (lf 1515657) (lf 138003608895536) (lf 1515657) (lf 1515657)) (lf 7121298999747529801888) (lf 3277089) (lf 7084387493895012302902)) (node (node (lf 2885984291) (lf 7305631313796454940698) (lf 2885984291) (lf 2885984291)) (lf 1695823) (lf 3391859) (lf 918839885153534016))) (node (node (node (lf 13221601413) (lf 1130496974085505032) (lf 13221601413) (lf 13221601413)) (lf 3154468903) (lf 1908964) (lf 7084387479601361141788)) (node (node (lf 9731940489) (lf 1130493677161185312) (lf 9731940489) (lf 9731940489)) (lf 1414164371814629418) (lf 25502318684) (lf 94565114265644)) (node (node (lf 837756402512576650) (lf 138002669535300) (lf 837756402512576650) (lf 837756402512576650)) (lf 15235375299) (lf 3522869) (lf 918834385582129206)) (node (node (lf 6778429477) (lf 127557308776480) (lf 6778429477) (lf 6778429477)) (lf 14027440272) (lf 3473789) (lf 7114244168))) (node (node (node (lf 106507) (lf 1130494775330652172) (lf 106507) (lf 106507)) (lf 8781505959783715651750) (lf 7449960551) (lf 85767947468828)) (node (node (lf 14161191059) (lf 138001058660388) (lf 14161191059) (lf 14161191059)) (lf 35738356244527) (lf 3195139) (lf 100062672109620)) (node (node (lf 846764701413179532) (lf 936830095480487944) (lf 846764701413179532) (lf 846764701413179532)) (lf 47834058006599) (lf 3227975) (lf 1035927976967716918)) (node (node (lf 819750800901554310) (lf 127557308825638) (lf 819750800901554310) (lf 819750800901554310)) (lf 1558295504352788506) (lf 100064618692662) (lf 1026932871938179148)))) (node (node (node (node (lf 1138821) (lf 125351439925338) (lf 1138821) (lf 1138821)) (lf 837765199679471754) (lf 15369789635) (lf 9060679770)) (node (node (lf 7527046280383705464964) (lf 1130488178931875862) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12282388643) (lf 2023651) (lf 819749695013699628)) (node (node (lf 10805764233) (lf 1130511270018580522) (lf 10805764233) (lf 10805764233)) (lf 175926222913568) (lf 3211543) (lf 6443188276)) (node (node (lf 53330676293661) (lf 127555698065428) (lf 53330676293661) (lf 53330676293661)) (lf 112163810721930) (lf 3424615) (lf 1026922976333529146))) (node (node (node (lf 1409359877) (lf 137999447662624) (lf 1409359877) (lf 1409359877)) (lf 130303739076749) (lf 61029808136231) (lf 85766739230748)) (node (node (lf 1695879) (lf 1130494776270176282) (lf 1695879) (lf 1695879)) (lf 105015642742935) (lf 8121147479) (lf 864785693569187884)) (node (node (lf 50029725442067) (lf 138001998348358) (lf 50029725442067) (lf 50029725442067)) (lf 9445602264933327044768) (lf 3457321) (lf 8412553067204515938358)) (node (node (lf 11208532131) (lf 7305658338692754096160) (lf 11208532131) (lf 11208532131)) (lf 14027448523) (lf 3408249) (lf 105561170034752))) (node (node (node (lf 73735) (lf 1130511267736879112) (lf 73735) (lf 73735)) (lf 7449468967) (lf 1630363545429098538) (lf 837755299711893532)) (node (node (lf 10805715081) (lf 138001058627616) (lf 10805715081) (lf 10805715081)) (lf 9224227824150620029098) (lf 2105581) (lf 94566053838892)) (node (node (lf 15944730714125) (lf 138003609075782) (lf 15944730714125) (lf 15944730714125)) (lf 55530505183301) (lf 3522875) (lf 100061598629942)) (node (node (lf 125905692565637) (lf 114361558663204) (lf 125905692565637) (lf 125905692565637)) (lf 1728707) (lf 3383707) (lf 8053850184))) (node (node (node (lf 1155211) (lf 1130507969470382092) (lf 1155211) (lf 1155211)) (lf 401453) (lf 16040902862) (lf 85769021243420)) (node (node (lf 1220629) (lf 138002669273124) (lf 1220629) (lf 1220629)) (lf 4362592303) (lf 3449251) (lf 102261695397940)) (node (node (lf 4228128799) (lf 122058139828232) (lf 4228128799) (lf 4228128799)) (lf 126457663250566) (lf 3359063) (lf 8412580091001303466042)) (node (node (lf 2617548809) (lf 127556101013566) (lf 2617548809) (lf 2617548809)) (lf 6510321741) (lf 102263910252602) (lf 1035940072535146572)))) (node (node (node (node (lf 1138823) (lf 8053932122) (lf 1138823) (lf 1138823)) (lf 24741897609229) (lf 1876069) (lf 125353654517856)) (node (node (lf 647185) (lf 1130496975025029142) (lf 647185) (lf 647185)) (lf 29140480991253) (lf 2056403) (lf 8412535047308448284716)) (node (node (lf 1515671) (lf 138003608846378) (lf 1515671) (lf 1515671)) (lf 141300197744825) (lf 3162395) (lf 8053801012)) (node (node (lf 10805829789) (lf 127557308678164) (lf 10805829789) (lf 10805829789)) (lf 114912724082885) (lf 3457387) (lf 1035930175990972474))) (node (node (node (lf 4630618117) (lf 16846143605) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488486540) (lf 135805324288199) (lf 85769020932124)) (node (node (lf 7600842271574581133446) (lf 1130507970409906202) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 9076626847213796245654) (lf 974903) (lf 918828888426643500)) (node (node (lf 85232590831888008332066826) (lf 138004682702958) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 5033730115) (lf 3309867) (lf 7527136373262611120182)) (node (node (lf 12013887651) (lf 7305703374689027883040) (lf 12013887651) (lf 12013887651)) (lf 13893198023) (lf 3506553) (lf 105561170067520))) (node (node (node (lf 1122439) (lf 138003608567816) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 15906676909) (lf 864776897476165660)) (node (node (lf 14027071633) (lf 1130514567882424352) (lf 14027071633) (lf 14027071633)) (lf 12953559227) (lf 7986864191) (lf 1035922480349102124)) (node (node (lf 51129237020685) (lf 1130534361910591562) (lf 51129237020685) (lf 51129237020685)) (lf 15369543875) (lf 3375425) (lf 1026920777310224438)) (node (node (lf 125355399856260) (lf 127558248333348) (lf 125355399856260) (lf 125355399856260)) (lf 47834326425623) (lf 3506559) (lf 126451891093576))) (node (node (node (lf 1155085) (lf 138003608600588) (lf 1155085) (lf 1155085)) (lf 106114751766673) (lf 3014766) (lf 85769960816668)) (node (node (lf 1286293) (lf 1130500274633703462) (lf 1286293) (lf 1286293)) (lf 96111964126363120197550110) (lf 3178765) (lf 105559559241780)) (node (node (lf 10805829787) (lf 1071978766232567816) (lf 10805829787) (lf 10805829787)) (lf 1663051) (lf 3473755) (lf 102261695512634)) (node (node (lf 1400875) (lf 114362498351174) (lf 1400875) (lf 1400875)) (lf 14966964382) (lf 105560230330379) (lf 8053801046))))) (node (node (node (node (node (lf 286725) (lf 125352379449430) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 15571075256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 23623114844) (lf 9060679752)) (node (node (lf 95118293082253) (lf 1130496974890811412) (lf 95118293082253) (lf 95118293082253)) (lf 105564995960976) (lf 974931) (lf 864785690750517292)) (node (node (lf 10256777031044682629126) (lf 138002669289510) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 864796144299262110) (lf 3162383) (lf 112156226453556)) (node (node (lf 12819095707) (lf 936856484028383244) (lf 12819095707) (lf 12819095707)) (lf 99739700883462732043010058) (lf 3490145) (lf 918836586618650682))) (node (node (node (lf 1597579) (lf 126451891093600) (lf 1597579) (lf 1597579)) (lf 1351106279510409228) (lf 128108474179749) (lf 8053932043)) (node (node (lf 1433745) (lf 1130512368188047382) (lf 1433745) (lf 1433745)) (lf 1499191) (lf 1126035161941164210) (lf 837764095133827116)) (node (node (lf 12416458889) (lf 1130512369932877872) (lf 12416458889) (lf 12416458889)) (lf 106115288670369) (lf 3178785) (lf 125352379449396)) (node (node (lf 864779649745649808) (lf 936857584211116054) (lf 864779649745649808) (lf 864779649745649808)) (lf 1062963875027697804) (lf 3457393) (lf 918839883140268096))) (node (node (node (lf 13221568645) (lf 1130491476527284232) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 9076870067985174806694) (lf 8412535038512355262492)) (node (node (lf 2214731785) (lf 138003608715290) (lf 2214731785) (lf 2214731785)) (lf 34638576115755) (lf 206716307161204) (lf 94566053756972)) (node (node (lf 711654513434574986) (lf 138003609010238) (lf 711654513434574986) (lf 711654513434574986)) (lf 14161600707) (lf 3391797) (lf 100061598515254)) (node (node (lf 3557138469) (lf 936856485370560544) (lf 3557138469) (lf 3557138469)) (lf 16040845519) (lf 3391869) (lf 1035933475465379904))) (node (node (node (lf 4899086345) (lf 1130488178260787212) (lf 4899086345) (lf 4899086345)) (lf 12819226791) (lf 7449960527) (lf 8486421093999130017820)) (node (node (lf 1812127763) (lf 1130494776941264932) (lf 1812127763) (lf 1812127763)) (lf 12684992669) (lf 2105536) (lf 100061598367796)) (node (node (lf 846764701413228692) (lf 16846225630) (lf 846764701413228692) (lf 846764701413228692)) (lf 1026932878448541828) (lf 3547567) (lf 100062672453686)) (node (node (lf 6912663591) (lf 936857585284857894) (lf 6912663591) (lf 6912663591)) (lf 1558296054712647706) (lf 9060286516) (lf 1026932871938129996)))) (node (node (node (node (lf 548899) (lf 126450683084890) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 122059750981706) (lf 783720904639398026) (lf 783720904639398026)) (lf 7181475939) (lf 9060565082)) (node (node (lf 112711552966797) (lf 138002669142036) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 679987) (lf 94565113954348)) (node (node (lf 10134659209) (lf 1130500274902138922) (lf 10134659209) (lf 10134659209)) (lf 35738356162593) (lf 3178773) (lf 6443155508)) (node (node (lf 14966841503) (lf 936839991890591764) (lf 14966841503) (lf 14966841503)) (lf 113813212455107) (lf 3424613) (lf 1035930175722438714))) (node (node (node (lf 7158066364012550996100) (lf 126451891126374) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 103915728511141) (lf 1062977070777794724) (lf 774704904928591900)) (node (node (lf 1695883) (lf 1130534358420930582) (lf 1695883) (lf 1695883)) (lf 105015777091751) (lf 2023543) (lf 864785692227010604)) (node (node (lf 828750302433935496) (lf 1071953476190060592) (lf 828750302433935496) (lf 828750302433935496)) (lf 9445602264933595545776) (lf 3211559) (lf 7527109351664846848054)) (node (node (lf 2886000675) (lf 127555698114586) (lf 2886000675) (lf 2886000675)) (lf 5302214727) (lf 3424627) (lf 105559156768832))) (node (node (node (lf 11074183301) (lf 1130500272620437512) (lf 11074183301) (lf 11074183301)) (lf 4228243499) (lf 61030076801099) (lf 7527109337371195686940)) (node (node (lf 10805715085) (lf 1130494776672829472) (lf 10805715085) (lf 10805715085)) (lf 1414164371814629402) (lf 2105595) (lf 94566053789740)) (node (node (lf 1286173) (lf 138003609059396) (lf 1286173) (lf 1286173)) (lf 8338874188302428700867) (lf 3359031) (lf 918834385984782390)) (node (node (lf 29140078338053) (lf 936839992964333604) (lf 29140078338053) (lf 29140078338053)) (lf 14027423888) (lf 3506557) (lf 8053768264))) (node (node (node (lf 221195) (lf 1130496974353940492) (lf 221195) (lf 221195)) (lf 1450033) (lf 61030076833871) (lf 85768350154780)) (node (node (lf 10403111059) (lf 1130507971080994852) (lf 10403111059) (lf 10403111059)) (lf 35738356244511) (lf 3219847) (lf 100063611633716)) (node (node (lf 1302559) (lf 936839991085285384) (lf 1302559) (lf 1302559)) (lf 98531217785703672605851654) (lf 3457353) (lf 1035927977907241014)) (node (node (lf 1035923583015338118) (lf 936856486444302384) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6510321755) (lf 100062672109579) (lf 112157300359244)))) (node (node (node (node (lf 1204357) (lf 125352379449434) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 15369789603) (lf 8053800971)) (node (node (lf 7527046286980976582794) (lf 1130491477466808342) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12282388627) (lf 2023635) (lf 819749695953223724)) (node (node (lf 1319063) (lf 1130512369530224682) (lf 1319063) (lf 1319063)) (lf 106115691421873) (lf 3227927) (lf 125351037190196)) (node (node (lf 10625612834976808796176) (lf 936856484565254164) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 113263322349706) (lf 3359083) (lf 102261695709242))) (node (node (node (lf 2483101701) (lf 137999716098084) (lf 2483101701) (lf 2483101701)) (lf 6936768500368374268044) (lf 13208400242012121219110) (lf 918820090991247388)) (node (node (lf 1433759) (lf 1130496975293464602) (lf 1433759) (lf 1433759)) (lf 7010591510958326464662) (lf 8121147447) (lf 864785694508711980)) (node (node (lf 50031738724379) (lf 138002266783818) (lf 50031738724379) (lf 50031738724379)) (lf 9445602263833815416992) (lf 3195179) (lf 8486340043499488362550)) (node (node (lf 11476967587) (lf 936839992695898144) (lf 11476967587) (lf 11476967587)) (lf 14027448519) (lf 3424633) (lf 105559559454784))) (node (node (node (lf 188423) (lf 1130512367248523272) (lf 188423) (lf 188423)) (lf 7449600047) (lf 1630363545428901930) (lf 864776896133988380)) (node (node (lf 11879456905) (lf 1130507970812559392) (lf 11879456905) (lf 11879456905)) (lf 9224227824150620029082) (lf 2105533) (lf 1026915280154820652)) (node (node (lf 18143888187405) (lf 1130534361642156102) (lf 18143888187405) (lf 18143888187405)) (lf 11953832472922519257092) (lf 3244351) (lf 100062672371766)) (node (node (lf 94569074278532) (lf 127555698196516) (lf 94569074278532) (lf 94569074278532)) (lf 1728659) (lf 3408255) (lf 125351439925320))) (node (node (node (lf 1269899) (lf 1130512367516958732) (lf 1269899) (lf 1269899)) (lf 4362477613) (lf 16040902830) (lf 85769960767516)) (node (node (lf 1243008891726479364) (lf 138003608797220) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 4228341815) (lf 3482023) (lf 102262634922036)) (node (node (lf 2080595991) (lf 999907978054778888) (lf 2080595991) (lf 2080595991)) (lf 1035941177349128326) (lf 3359067) (lf 864793390150582330)) (node (node (lf 3288653833) (lf 114362364133444) (lf 3288653833) (lf 3288653833)) (lf 6510321693) (lf 102261695397895) (lf 112158239965260)))) (node (node (node (node (lf 1204359) (lf 1035953265466703968) (lf 1204359) (lf 1204359)) (lf 26941055082509) (lf 1603345245797105732) (lf 9060565088)) (node (node (lf 253963) (lf 1130500273559961622) (lf 253963) (lf 253963)) (lf 1387172460461703204) (lf 2056371) (lf 819749697295401004)) (node (node (lf 12416458901) (lf 138004279935018) (lf 12416458901) (lf 12416458901)) (lf 106115691323553) (lf 3195163) (lf 125351037239348)) (node (node (lf 12953329823) (lf 7305631311597431685142) (lf 12953329823) (lf 12953329823)) (lf 114912724082829) (lf 3285391) (lf 1035930176930496570))) (node (node (node (lf 4630683653) (lf 1130480481410842632) (lf 4630683653) (lf 4630683653)) (lf 8707709974640019669132) (lf 135805324288167) (lf 85769960456220)) (node (node (lf 1187857) (lf 1130511268944838682) (lf 1187857) (lf 1187857)) (lf 9076653869361651826838) (lf 7986667575) (lf 918828890037256236)) (node (node (lf 85232590957989897477251082) (lf 1130511271360757822) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 5033746499) (lf 3440941) (lf 864791190053584950)) (node (node (lf 15235113123) (lf 891813892027105312) (lf 15235113123) (lf 15235113123)) (lf 14966972619) (lf 3539321) (lf 1026926274868412480))) (node (node (node (lf 1237127) (lf 138004279656456) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 15906480301) (lf 85769960620060)) (node (node (lf 14027202705) (lf 138002669240352) (lf 14027202705) (lf 14027202705)) (lf 12685107373) (lf 25636552814) (lf 94566053920812)) (node (node (lf 88521223397517) (lf 14899871861) (lf 88521223397517) (lf 88521223397517)) (lf 15369609413) (lf 3408193) (lf 1035927976699183158)) (node (node (lf 125355869642884) (lf 936845490656772134) (lf 125355869642884) (lf 125355869642884)) (lf 1540295949585891350) (lf 3539327) (lf 8053932104))) (node (node (node (lf 42334217805837) (lf 1130534357749841932) (lf 42334217805837) (lf 42334217805837)) (lf 864788446912544912) (lf 24696963120) (lf 1026906484061798428)) (node (node (lf 1220741) (lf 138001058676774) (lf 1220741) (lf 1220741)) (lf 106115691405495) (lf 3195149) (lf 1026926274868150324)) (node (node (lf 10805829783) (lf 7305604284502109274124) (lf 10805829783) (lf 10805829783)) (lf 50032947060803) (lf 3490139) (lf 102262635036730)) (node (node (lf 58827831877675) (lf 122059079745606) (lf 58827831877675) (lf 58827831877675)) (lf 1826974) (lf 9060401224) (lf 125351037239382))))) (node (node (node (node (node (lf 548869) (lf 126450951569494) (lf 548869) (lf 548869)) (node (lf 102816082665643) (lf 130857454469230) (lf 102816082665643) (lf 102816082665643)) (lf 193520556802080) (lf 7114244107)) (node (node (lf 112710479126669) (lf 1130500273425743892) (lf 112710479126669) (lf 112710479126669)) (lf 105564995944592) (lf 974899) (lf 94563771777068)) (node (node (lf 84023517546408279781031942) (lf 138003608813606) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 864796144030826654) (lf 3211535) (lf 112156629106740)) (node (node (lf 14966579355) (lf 936857583540027404) (lf 14966579355) (lf 14966579355)) (lf 99740291179273090748661770) (lf 3514795) (lf 102261695627322))) (node (node (node (lf 1335443) (lf 8053932128) (lf 1335443) (lf 1335443)) (lf 97318390292645) (lf 1062977070778040516) (lf 6715389547731715719196)) (node (node (lf 1695889) (lf 1130514567211335702) (lf 1695889) (lf 1695889)) (lf 34638307680279) (lf 991349) (lf 8412553061706957799468)) (node (node (lf 1319049) (lf 1130514568956166192) (lf 1319049) (lf 1319049)) (lf 141300197695665) (lf 3211553) (lf 126451891093556)) (node (node (lf 1335331) (lf 999907978994302998) (lf 1335331) (lf 1335331)) (lf 1062962225558880396) (lf 3482023) (lf 918839883542921280))) (node (node (node (lf 10000375941) (lf 1130493675550572552) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 15638249700) (lf 819740901202378780)) (node (node (lf 3288473609) (lf 138004279803930) (lf 3288473609) (lf 3288473609)) (lf 34638576115739) (lf 25233924212) (lf 94564443177004)) (node (node (lf 837756402579759242) (lf 138004280098878) (lf 837756402579759242) (lf 837756402579759242)) (lf 15235342531) (lf 3424565) (lf 100062672257078)) (node (node (lf 6778363941) (lf 999907979665391648) (lf 6778363941) (lf 6778363941)) (lf 14027440332) (lf 3416479) (lf 105561170198592))) (node (node (node (lf 9740205138888510980100) (lf 1130491476795719692) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452263) (lf 909415) (lf 918820093004709916)) (node (node (lf 10403094675) (lf 1130496975964553252) (lf 10403094675) (lf 10403094675)) (lf 1564735) (lf 3162371) (lf 100062001020980)) (node (node (lf 846764701413228684) (lf 130856782831726) (lf 846764701413228684) (lf 846764701413228684)) (lf 1630279) (lf 3178821) (lf 100063611977782)) (node (node (lf 88859811120685952352403462) (lf 999907980068044838) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1558296054712582170) (lf 9060433972) (lf 112157300310092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7114326106) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199746654346) (lf 15571075280) (lf 837765199746654346) (lf 837765199746654346)) (lf 7181492323) (lf 7114276875)) (node (node (lf 6346382602072256233604) (lf 138003608666132) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 3959873587) (lf 13651122103079349665842) (lf 94566053478444)) (node (node (lf 12416376981) (lf 138001058709546) (lf 12416376981) (lf 12416376981)) (lf 175926223028272) (lf 3227925) (lf 7114244148)) (node (node (lf 8191210140627843104918) (lf 999890386673778708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 927853687049044106) (lf 3457381) (lf 102261695660090))) (node (node (node (lf 1089541) (lf 137998105485324) (lf 1089541) (lf 1089541)) (lf 97318390243469) (lf 1892455) (lf 774704905868115996)) (node (node (lf 1302663) (lf 1130491477735243802) (lf 1302663) (lf 1302663)) (lf 105015777091735) (lf 991351) (lf 864785692898099244)) (node (node (lf 1269787) (lf 1130534360165761072) (lf 1269787) (lf 1269787)) (lf 9445602264933595545760) (lf 3227943) (lf 837769592289312822)) (node (node (lf 3422904355) (lf 7305649331493499338784) (lf 3422904355) (lf 3422904355)) (lf 7449731147) (lf 3252619) (lf 1026926274868330560))) (node (node (node (lf 13221798021) (lf 138001058430984) (lf 13221798021) (lf 13221798021)) (lf 7449468971) (lf 61030076604459) (lf 837755298638151708)) (node (node (lf 11879456909) (lf 1130496975696117792) (lf 11879456909) (lf 11879456909)) (lf 1414162721943142426) (lf 2056429) (lf 1026915279752134700)) (node (node (lf 18143888236565) (lf 1130514570432561222) (lf 18143888236565) (lf 18143888236565)) (lf 1613893) (lf 3359035) (lf 918834386655871030)) (node (node (lf 55528894341157) (lf 936845490522554404) (lf 55528894341157) (lf 55528894341157)) (lf 1728595) (lf 3539325) (lf 7114276936))) (node (node (node (lf 352267) (lf 1130500272888872972) (lf 352267) (lf 352267)) (lf 4362477615) (lf 7449960527) (lf 1026906483659063324)) (node (node (lf 14161240211) (lf 1130512369127571492) (lf 14161240211) (lf 14161240211)) (lf 4362592315) (lf 3227907) (lf 102260621656116)) (node (node (lf 2214846491) (lf 999890385868472328) (lf 2214846491) (lf 2214846491)) (lf 127007486173379) (lf 3195211) (lf 100063612059702)) (node (node (lf 1035927981531652230) (lf 936857585955946544) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6241869901) (lf 100064887128118) (lf 112158239883340)))) (node (node (node (node (lf 1335429) (lf 126450951569498) (lf 1335429) (lf 1335429)) (lf 26941055131685) (lf 15504007363) (lf 9329115226)) (node (node (lf 7527046286980775231620) (lf 1130493676490096662) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12550824099) (lf 2023603) (lf 819749696221659180)) (node (node (lf 12416376969) (lf 1130514568553513002) (lf 12416376969) (lf 12416376969)) (lf 106115691389105) (lf 3277079) (lf 126450683035700)) (node (node (lf 87046201075363972919820304) (lf 936857584076898324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1679437) (lf 3391851) (lf 102262635233338))) (node (node (node (lf 4630585349) (lf 138000118751274) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488486564) (lf 131407277777095) (lf 85767947190300)) (node (node (lf 1695903) (lf 1130500273828397082) (lf 1695903) (lf 1695903)) (lf 9076653869361651925158) (lf 974951) (lf 94566053642284)) (node (node (lf 50031738740763) (lf 16846028984) (lf 50031738740763) (lf 50031738740763)) (lf 1597507) (lf 3244331) (lf 837769593363054646)) (node (node (lf 12013838499) (lf 999890387479085088) (lf 12013838499) (lf 12013838499)) (lf 14966989007) (lf 3449251) (lf 1026926274868363328))) (node (node (node (lf 319495) (lf 1130514566271811592) (lf 319495) (lf 319495)) (lf 11879702699) (lf 1630361895557480490) (lf 864776896402423836)) (node (node (lf 14026940553) (lf 1130511269347491872) (lf 14026940553) (lf 14026940553)) (lf 9224227824150619963546) (lf 1941693) (lf 1026915281094344748)) (node (node (lf 51129505521685) (lf 138002669584458) (lf 51129505521685) (lf 51129505521685)) (lf 13758931139) (lf 3277119) (lf 100063611895862)) (node (node (lf 125355869642914) (lf 936857585150640164) (lf 125355869642914) (lf 125355869642914)) (lf 1613973) (lf 3441023) (lf 125352379449416))) (node (node (node (lf 1400971) (lf 1130514566540247052) (lf 1400971) (lf 1400971)) (lf 532529) (lf 16040706222) (lf 1026906483659112476)) (node (node (lf 1220755) (lf 1130534359360454692) (lf 1220755) (lf 1220755)) (lf 4228341807) (lf 3383707) (lf 105558888153140)) (node (node (lf 4228112411) (lf 122059750440968) (lf 4228112411) (lf 4228112411)) (lf 40136939708425) (lf 3391835) (lf 864793391090106426)) (node (node (lf 3288637449) (lf 122058945527876) (lf 3288637449) (lf 3288637449)) (lf 6241755165) (lf 102261695397899) (lf 125351037190230)))) (node (node (node (node (lf 1335431) (lf 125351439925344) (lf 1335431) (lf 1335431)) (lf 1351106279510458404) (lf 1603345245797105700) (lf 9060679776)) (node (node (lf 81605370723245044590002182) (lf 138001058545686) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1387172460461703188) (lf 1859795) (lf 819749698234925100)) (node (node (lf 12416360585) (lf 1130534359763107882) (lf 12416360585) (lf 12416360585)) (lf 141300197744817) (lf 3244315) (lf 7114326068)) (node (node (lf 10805813393) (lf 999890386807996438) (lf 10805813393) (lf 10805813393)) (lf 114912724033677) (lf 3375473) (lf 102262635315258))) (node (node (node (lf 9463472261) (lf 1130484879457419272) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 128108608413863) (lf 819740898920677404)) (node (node (lf 1140957193) (lf 1130512368456482842) (lf 1140957193) (lf 1140957193)) (lf 9076653868811560468630) (lf 16577781943) (lf 94564040491052)) (node (node (lf 85232590957989897410068490) (lf 1130512370872401982) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 13356277955) (lf 3457325) (lf 8412580088802280210486)) (node (node (lf 8338730055520019054755) (lf 127555698163744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040714443) (lf 3187075) (lf 105560230592576))) (node (node (node (lf 1368199) (lf 1130534357481406472) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 1957999) (lf 918820091930968092)) (node (node (lf 1204243) (lf 122056529059872) (lf 1204243) (lf 1204243)) (lf 12685107357) (lf 210014640652350) (lf 864791188308672564)) (node (node (lf 86322065875085) (lf 16846143696) (lf 86322065875085) (lf 86322065875085)) (lf 13758931077) (lf 3440961) (lf 100062672404534)) (node (node (lf 1368103) (lf 114361558679590) (lf 1368103) (lf 1368103)) (lf 51133398212635) (lf 85771235835932) (lf 112156226535500))) (node (node (node (lf 80999653353768227677749252) (lf 1130485979774369812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 105564995961004) (lf 24696963120) (lf 1035913683316555804)) (node (node (lf 10537312389) (lf 1130507971215212582) (lf 10537312389) (lf 10537312389)) (lf 106115691372703) (lf 3244301) (lf 105560230330420)) (node (node (lf 12819112095) (lf 7305631306099873546252) (lf 12819112095) (lf 12819112095)) (lf 58829979623499) (lf 3318163) (lf 918836584605384762)) (node (node (lf 90067113590792198824411146) (lf 127556637884486) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14966964382) (lf 9060433992) (lf 7114326102))))) (node (node (node (node (node (lf 286739) (lf 126451891093590) (lf 286739) (lf 286739)) (node (lf 102815948431523) (lf 936857586895470654) (lf 102815948431523) (lf 102815948431523)) (lf 1859683) (lf 126452897726554)) (node (node (lf 112711552868493) (lf 1130507970007253012) (lf 112711552868493) (lf 112711552868493)) (lf 1466419) (lf 811091) (lf 94564040212524)) (node (node (lf 12282159251) (lf 138004279902246) (lf 12282159251) (lf 12282159251)) (lf 860289795624386718) (lf 3244303) (lf 112158239719476)) (node (node (lf 12819095703) (lf 127557308612620) (lf 12819095703) (lf 12819095703)) (lf 99740291233317385855918090) (lf 3375461) (lf 102262635151418))) (node (node (node (lf 1597587) (lf 1035953266674679908) (lf 1597587) (lf 1597587)) (lf 97318390292621) (lf 1062977070778040484) (lf 774704903854850076)) (node (node (lf 1302667) (lf 138002669158422) (lf 1302667) (lf 1302667)) (lf 34638307581975) (lf 958565) (lf 837764095804915756)) (node (node (lf 1515681) (lf 138002669371440) (lf 1515681) (lf 1515681)) (lf 141300197630113) (lf 3244321) (lf 8053932084)) (node (node (lf 2617548835) (lf 122059750555670) (lf 2617548835) (lf 2617548835)) (lf 1062963875027648652) (lf 3359091) (lf 918839884214009920))) (node (node (node (lf 11074117765) (lf 1130494775062216712) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 1908966) (lf 819740902141902876)) (node (node (lf 3288604689) (lf 1130534358689366042) (lf 3288604689) (lf 3288604689)) (lf 34638576050203) (lf 2056379) (lf 1035922479141044268)) (node (node (lf 837755303000948874) (lf 1130534361105285182) (lf 837755303000948874) (lf 837755303000948874)) (lf 14161633475) (lf 3473717) (lf 100063611781174)) (node (node (lf 3557072901) (lf 1044943975939096608) (lf 3557072901) (lf 3557072901)) (lf 114912791199888) (lf 3441021) (lf 112158239719496))) (node (node (node (lf 79174032212100) (lf 1130493675819008012) (lf 79174032212100) (lf 79174032212100)) (lf 16040583343) (lf 909391) (lf 918820093944234012)) (node (node (lf 12013707411) (lf 1130500274499485732) (lf 12013707411) (lf 12013707411)) (lf 35738356244535) (lf 3187075) (lf 1026920777309929524)) (node (node (lf 846763051944411276) (lf 138004683014254) (lf 846763051944411276) (lf 846763051944411276)) (lf 47833655337027) (lf 3211591) (lf 1026920778652483638)) (node (node (lf 127005875298467) (lf 122059750686758) (lf 127005875298467) (lf 127005875298467)) (lf 12765561280206010400794) (lf 100062672109575) (lf 112158239834188)))) (node (node (node (node (lf 1106053) (lf 8053850202) (lf 1106053) (lf 1106053)) (node (lf 837764100167843978) (lf 130857454665838) (lf 837764100167843978) (lf 837764100167843978)) (lf 15504023779) (lf 9329000538)) (node (node (lf 7526974222789667537028) (lf 1130534358286712852) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12550856883) (lf 2056439) (lf 6863008545114027376684)) (node (node (lf 1237141) (lf 1130507971483648042) (lf 1237141) (lf 1237141)) (lf 175926223028256) (lf 3162391) (lf 8053768244)) (node (node (lf 1318945) (lf 114361558532116) (lf 1318945) (lf 1318945)) (lf 113263389532298) (lf 3539301) (lf 102262635184186))) (node (node (node (lf 872488965) (lf 137999045009434) (lf 872488965) (lf 872488965)) (lf 130304007577741) (lf 61029808365639) (lf 819740897712701468)) (node (node (lf 1433735) (lf 1130493676758532122) (lf 1433735) (lf 1433735)) (lf 101717107859607) (lf 8121147495) (lf 8412580083304722071596)) (node (node (lf 32437539397651) (lf 138001461477438) (lf 32437539397651) (lf 32437539397651)) (lf 9445602264933595480224) (lf 3260711) (lf 837769592691966006)) (node (node (lf 6644129827) (lf 936838893184253984) (lf 6644129827) (lf 6644129827)) (lf 7449731143) (lf 3375481) (lf 105560230510656))) (node (node (node (lf 1105927) (lf 1130507969201946632) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 1630363545429098570) (lf 837755299040804892)) (node (node (lf 14026940557) (lf 1130500274231050272) (lf 14026940557) (lf 14026940557)) (lf 105015911211163) (lf 2056381) (lf 94565114314796)) (node (node (lf 18143888236557) (lf 138002669551686) (lf 18143888236557) (lf 18143888236557)) (lf 42336097181763) (lf 3391803) (lf 918834387595395126)) (node (node (lf 125905692565667) (lf 1044931881579446308) (lf 125905692565667) (lf 125905692565667)) (lf 6107619411) (lf 3359103) (lf 8053801032))) (node (node (node (lf 614411) (lf 138001058463756) (lf 614411) (lf 614411)) (lf 4362477613) (lf 7449927759) (lf 1035913683048022044)) (node (node (lf 7748434236364146507923) (lf 1130514568150859812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362592311) (lf 3293443) (lf 102261024309300)) (node (node (lf 2214846487) (lf 114361558433800) (lf 2214846487) (lf 2214846487)) (lf 113263053914246) (lf 3490125) (lf 864793389076840506)) (node (node (lf 3288653861) (lf 127557308907568) (lf 3288653861) (lf 3288653861)) (lf 6241869853) (lf 102263641817146) (lf 1026932872340865100)))) (node (node (node (node (lf 1597573) (lf 126451891093594) (lf 1597573) (lf 1597573)) (lf 26941055131661) (lf 15504007331) (lf 125353386082400)) (node (node (lf 385041) (lf 1130494776001740822) (lf 385041) (lf 385041)) (lf 12550824083) (lf 2056419) (lf 819749696624312364)) (node (node (lf 1237129) (lf 138002669322282) (lf 1237129) (lf 1237129)) (lf 106115691389089) (lf 3293463) (lf 7114276916)) (node (node (lf 10625756967207516225552) (lf 999907978860085268) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1495245658989871172) (lf 3441003) (lf 1026922976736215098))) (node (node (node (lf 1409392645) (lf 138000521404464) (lf 1409392645) (lf 1409392645)) (lf 8707655931444491223180) (lf 131407277777063) (lf 85768349843484)) (node (node (lf 1695919) (lf 138001058578458) (lf 1695919) (lf 1695919)) (lf 9076653869361651925142) (lf 974935) (lf 918828888023990316)) (node (node (lf 85231410240267290920763402) (lf 16846143672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4765294659) (lf 3260715) (lf 837769594302578742)) (node (node (lf 11476983971) (lf 7305676353091263610912) (lf 11476983971) (lf 11476983971)) (lf 16040730831) (lf 3473785) (lf 105560230543424))) (node (node (node (lf 581639) (lf 138002669043720) (lf 581639) (lf 581639)) (lf 11879702695) (lf 15906676941) (lf 864776896805077020)) (node (node (lf 11879587985) (lf 1130512368859136032) (lf 11879587985) (lf 11879587985)) (lf 9224218816401005428890) (lf 140754267504828) (lf 1035922479409578028)) (node (node (lf 51129505521677) (lf 138003609108554) (lf 51129505521677) (lf 51129505521677)) (lf 125907840311491) (lf 3309887) (lf 100062001315894)) (node (node (lf 1026915284114751620) (lf 127557308809252) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14094467220) (lf 3473791) (lf 126450951569480))) (node (node (node (lf 1663115) (lf 138002669076492) (lf 1663115) (lf 1663115)) (lf 106114751783085) (lf 131407076245678) (lf 85769021292572)) (node (node (lf 10537312403) (lf 1130496976098770982) (lf 10537312403) (lf 10537312403)) (lf 4228341791) (lf 3178761) (lf 105559156588596)) (node (node (lf 4228112407) (lf 127557308579848) (lf 4228112407) (lf 4228112407)) (lf 180324806475844) (lf 3440987) (lf 102260621770810)) (node (node (lf 162730942447652) (lf 127556503666756) (lf 162730942447652) (lf 162730942447652)) (lf 1827022) (lf 102263910383674) (lf 7114276950)))) (node (node (node (node (lf 1597575) (lf 125352379449440) (lf 1597575) (lf 1597575)) (lf 1351106279510458380) (lf 13134604253569890156580) (lf 8053850123)) (node (node (lf 1187975) (lf 1130507970141470742) (lf 1187975) (lf 1187975)) (lf 11363716796102272647188) (lf 1859763) (lf 7084387488397454164012)) (node (node (lf 1220745) (lf 138001058758704) (lf 1220745) (lf 1220745)) (lf 141300197744801) (lf 3277083) (lf 8053850164)) (node (node (lf 12953329821) (lf 122058139942934) (lf 12953329821) (lf 12953329821)) (lf 130305886822541) (lf 3408241) (lf 105559559307328))) (node (node (node (lf 10000343173) (lf 1130485978969063432) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 131407143297191) (lf 819740900128636956)) (node (node (lf 2214731789) (lf 1130514567479771162) (lf 2214731789) (lf 2214731789)) (lf 12953526455) (lf 206716307161204) (lf 94564443144236)) (node (node (lf 102814874558611) (lf 1130514569895690302) (lf 102814874558611) (lf 102814874558611)) (lf 13624713411) (lf 3522861) (lf 864791191127326774)) (node (node (lf 1351717) (lf 7305766425083811184672) (lf 1351717) (lf 1351717)) (lf 14966972615) (lf 3219847) (lf 105561170116672))) (node (node (node (lf 1630343) (lf 1130484879725854732) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 7449960551) (lf 918820092333621276)) (node (node (lf 1543675923) (lf 138003608764448) (lf 1543675923) (lf 1543675923)) (lf 12953559213) (lf 25636552766) (lf 100060390408244)) (node (node (lf 88521223348365) (lf 16846225616) (lf 88521223348365) (lf 88521223348365)) (lf 125907840311429) (lf 3473729) (lf 100063611928630)) (node (node (lf 3691307043) (lf 122058140074022) (lf 3691307043) (lf 3691307043)) (lf 50033349713947) (lf 1035913685531148316) (lf 112158239801420))) (node (node (node (lf 81000833945388945089052676) (lf 1130488178797658132) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 97318457409680) (lf 3014704) (lf 1035913684256079900)) (node (node (lf 1237015) (lf 1130512369261789222) (lf 1237015) (lf 1237015)) (lf 864796144299327662) (lf 3260685) (lf 105561169854516)) (node (node (lf 14966595743) (lf 8781442889593360089100) (lf 14966595743) (lf 14966595743)) (lf 58829979639883) (lf 3408225) (lf 918836585008037946)) (node (node (lf 90068884478223274941366282) (lf 14899871928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14966964382) (lf 125353386082376) (lf 8053850198))))))
set_option maxRecDepth 524288 in
private def p20957 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5c53e8a9503de07cc0ef8a9b162e212456088e4962f090c02a806d08c2119c58ac1ff15f3027455185329537030458080c710ca2a6c464421b84362be44354aeb875a0ebc58844eb80aa13d4123806d013a141427585330356125c24781ff089a215458883b90862110c5754b13835610c40f24afd82022262546c0c515fa113442a44e783de07cc422421b8436085c472410d898e061c1568a8d05fe0c1c18480b704be043408a8b00821b29d45648a75021a04540f98840821b04540868b1309ce148c58a81f310852c560c9814d07fa2232589c055048e140c04e83ad075e07cc588c8550772214a587c5e107ee2412586c14b03252c2e1d683af12020ee447f410580a602745668104961310044824b07853629841654b058ba21532561c0c501822b0c549883a960702d4183439b80ee0ee41c788730736253a580c0c7018a210a57fc4a9053629a42604afd952a031c06288cd0246212257dc16f02e622b257cc21510cd2bde2a1829a95eb131c24d848f02fa2a7415c830695e72404218894c89f716fc27d4a2f891a132451785a694e329c426f4587943a161a578c94f14422572577c0cf15db011c0464aeb88c21b5a574c16d029e027403f8ae78a0616f427c4ae580e200f40464ae3898e11843cc4ae1899e044456fc10b02c52b76267803d007e059a549c3b115252b6e1d683af12992b6602a805711fd2b5e0d28210952701c45494ad5898e01ac03688b5121629bc12f8ad3804a0842565c25f04212b1655688ce951305b40b788b51512226a55bc3ad075e24941dc892294eb01cc544491f877225422f0ca7515562a5427a8ab7121a13d453a8ab704c6133c26584c70bc20ccc56883028bc3247c27a8a75156e2aac131817d0bc221ba560c0411489178602e82170bc22b2c06c89348bc301dc2f0844d1265247e27a8a75156e247a55cc3b101712ade5558a9504c6017426382ab153a0c1c0f480a7016a05ac0c58029034a06c41c98ab71252014c48c89571582085410b886694eb098c02e8ab903622b1453a8ad1831624da567c5ad0a252b3628985ad0a0d29d61318a7500e20174565c0b9126a0ed449b4ac980d601b44594ac3818a215a55ec04703a52ae655c8abc82bf01c40af8a82957f16f42874abd84c6131c18382ab157e00f455e4ab9831623cc0c5892909ea098c0388ab515722b0c0d4817d030e062c0b580b500ba08545628071113a24d40298ac1152624ca563c26300ba2b1615581e89587098c02e81e90556243255cc4cf099a098c0388ab5046a13d400a802500522a6455f80a1016a05ac0c5817d011a0e4c0b18919034a2ae402988f3158624a228fc59b0a3d2b0e0fa8215158224cc08e88549583093403683ad089a07fc29984eb0a0a027406388de957f133c266826300e22ad411a84cb098e0c0c18382ab14ea0ccc0cf808c957b23a455dc91f03ea213255cc263098e2adc18382ab0562227255bc18b030e22a253ac4cf0996131c05080cb14e92ad626381b704212ace263831505560bfa558c30905460bfa557c17302012ab60ad8aa09557133c26684c7047208f403a825f154d2aa611e8aa783660842552c3bb08012a8e2df8504863705f4263825906360c0a53bc4cf0996131c53b4a87898e0c0c05c83090752064c04e8a870a452a862638a9f80e60512542ca85029e01c443d4a7f8936123c02d805d057229fa54ec4c702fa0c5c1814a9b808e01c426780c903a60234012811d02c62a660c18a6e952f143c2de84f6952b131c0edc07503b52a4e1cd838e9523174c547c5c50b292a262638a8883b7097c10641d583aa00540ed4a8d898e0ab418b82fe951701cc544c0eb02912a1e2de8502950b052c0a6814f111e21ec541c04501192a064a983b912b129fe26380ad015e0c1a53ec4c714f70284051830694f306c40f445a38bae11ec279c4f30b4529de05180d314eb0ccc1814a1f895a137450f84be94e7005c01481d289eb0b9423c859d09ea173c2704a718b9e13d42e0c5c1099129be2638a6d80e60522510c3bf08010c062568a2085ff0c0405982fe94c329842a64a6b895a137a534c5b114cf17142a144f18b6613c42ae830c8ab313d42ac4a658972137a2a5c5d10a95298e0ce80f902c529862e88540949b0a742a2c4c9149a15122d5c5ab091915ce2e885728ae317442b84a5f8b6a151252ec25d0415296e22b835b0741296626d84790b9e17442ce43cb897e100c2d985b50b010f161e280a5079506d60da81b314a9295e1698a5500ea06cc12f820a877301dc1dc834107250b5e26382db05ad295626382d694a7028405283f894a3017c1b74a4f8992162c526c5b50b8d292e03b885907760e4a524c0b30345291e02c80d300cd291602c80669487035c191828294830ed41e480a107f90fee2638784871b01dc19f838c87ef0fec05a83f6947f016406a8066947b05fc51dc3b507f90e361cc83b1071928e6264830d0b8617142ad4a3785c6135a51ac3ed06fa28ce1f08a31899215cc517c5d10b8128b6130820c94571294260841d145316c42c4c5c50b11289e10e84c90a7a16942e44a2588b6135a511c3eb07c5288626084dd143f16bc50ec5d10b9d286e0768142898b12942624a19894a12cc26143d387a20f4c0154a1784e611fa50ac3eb14270f3c1f04a1187e20e5a25fc4a5097d) (ReplayFast.packedGroup 6 0x126c24782b706362aea0e0c727038e04640308793057e131c3e2879d032f0bb42a64171838607d40df81c7023201843c982bf095229d403984cf0936123c26684c715f205c42d9828b053216d43b986a70aba0c3417282bd05ee149411d8b27110505c625481c7023201843c98af90b6616d42c0855d0b5e17442e785b70b4a15ac2d885c50a9e150c25681c9038607040fa81bf057e014453a80730546126c24b848f099a131c14e87850186065c18682e502e20bc41768b3f057a17d43cb8429069a1de42928377013a141c2d6851305ee226406f8afc85ef131c17b437789b60ebc1bb4525899a133c4174197898e17e43db8773059a0b2c12581ff02e214cc2df85250326065c1f784028f0b046453a81c70546131c449831101be17e43b982cd05961e141258b4e905f07e411a823b019a0ab22a6c28b01360b2c0fa854c8f2729d424d848f02562a6c15b478582ee29ac16585d30ea717142a7452780a2030c0b7819302022b3c293474d81420a0a08cc11910fe048445b46e9819a2d8219ec05f07660cf41b746398a7215f428045ed915e1566066822d04f5046645b812702310ab612b8282823322dc0e388ad023205c453e82ad1171046608c88b5099e03c40b188b7038e0afc2ac885f0bd622bc0668071054618e445c86e9055e095c4488ab504f6014c58b88b31592084c28a824b0352166c2f646e9838e22dc15f88b1167607c408a88408c73046445a84cf01e2058c45b81c7057e156442f85eb115e033415182ab055a0964458889104f601540d38b170426089c28a88b31592166c12485ed8a6e07fa2acc4c70c721964328828b05da156208cc4cf01e2058c45681c7116e0afc26381190c721964328830b013622e40f782ab1161046607888ad02aa031c0e388b7057e0a8c08c8129112229f44208053162e07cc28788b10b7a0aac29188b906161f140cb83cb895a0f2a2f5c071019a08b457645e7863622d217bc1b704ba084217ac8b103e622d20e3c7850ea60bcc26785ed031e2d640e3887f105e1d4c59a8b3d09960b94196811905ee22420e3c3f70ea61e145ac85ed038e0bcc446883905ed071e17982f514ea063c0e387930996133c59a8b3d05ca063c5aa832e838f1d742f585e714ea01cc26584cf166a2cf4172832f098e225437481c1038e070c34d8b63028a29bc0b4808b004e0374113874d0722226445281ff06f613be29c800d0afa13ba5b1ca750f252d86116827e96bf095c0f444c18982220626485b10b8a170a418c35b085117b63a9878505e61d4c59a8b3d098e17b4418819f033605144618a3d118120c65ac88ad1062220453a82f711251db6009803d02d2051a17bc0df0ea61e1417b82f50bd6179c08085150dd21db42cd828b095a130c29b85b10b8a150c2a7829b059a07040e181fe96b3131c5ac807301ca03e40a34b5d8b3614225acc0f1105e1e145ae86e90eda0a2c5ac829c96bb1e14179875296b7096c5904793830a22a23c2c4c70e6a12e4378879d0952131c3c6878509861e4c1e785b10aea288a5acc5490ac616ec57c4a7784ae29e23a9c4c70ea61bc425484c714ee1e725a8c4c7062a0bfa53bcaf914ee16ba3a9cb510dd22d4414582cb0aa2158c2ed8b330ea52be625684c095ab233c0f98ac110852a2656a8a8912162adc42581ff01862be25abc18512852d5603984c7029205142678025002603940e9822d02d12d4e2e985758b8a15d25a8ca650ba617142a78b24969f07fc0808b4d959e14d25a5c5b50b652d2618d8aaa968f22745a2ca75116d2d0e254828b05392d061c9893e966f08444874b358612131c59b8b34967b131c59e4b3f898e1a9c17686b0967b2cdc3b94b3b916222e424d848f098e224415e82a7166e1cd259cc315116d2cde17982ed0e7d1566165854d861a15642a64b3585de1cd2599c4b709bd2cc6145829a965f24fc1d68946965701cc2638b2a965b060c1834b2b841e083401280b314dd2ca60fc8323155a086c436821911cd29d60c08a74964f01cc26380e502ba051a592c28d05e60b2a0afc0cb02bd2c8e1338b21876e11d253bc5d10b9e29aa068c8b3089a22fa01dc26b0bc200ec47d81ef03e623a44268ac10142034453b4b1f876e2c761e1895c96370f0c23a4b198482090c47b4b07951a0c1a57dc1f511c52bae13384749537039454c403b84d600ec5874a838142029c541485f95362bac42f814d10c52bae0a9814f10fd2a6e44088ad02a221920ebc4c703ad026e254809a807700ec13384c703ae099c546c0b508e9292e1d4847483af0c1c15f83028077046c01d410d91b205bc452403b807604340b584c70d921a9c0f7813503ae048c08a8a7c83af131c35382e514de009400981d310661a2c04dc28b160d00ee086809b02d6090c02a8a95098e046c36486a703e6139c09a884910b621040d58a6f03fe0094009802701ba039429a81d7149620f42d6842310aa13b442883390076003253ecafb112205b444944eb82d623340b6816f116629d444c411b88c213d2086c4f50486015454a810d14fa07cc2758123023620fc424883d00da06ac06f81010a2a166c29b846f03fe2b0c54644eb83e607bc27a81dd152a2a6c094884915d613aa58bc10101c6037c43f446f80aa1424297809d08de079254dc0bb1602031c56088c894fb13d426382a305fe)) (q (ReplayFast.packedGroup 6 0xbbc563426d898e1cec179876e832f05cc465817f120905ce0b9826d032e062c4824197832e062c56a4197832e0a8c0c58b51126d065e23581f305d222d445b8315032d0ba60b581f30186014403580e3055a149c28a814b029e166c0cb85090a5e07c4174831510de17ac47446f1858e0be22fcc0b50ab302cc23a4173898e0c240b982a305fe09b2287c0b3014e131c0d281ab166d09b6235818f01fe0fdc0c641738612030c235816b014202cc0288173032e22c403582ad0a1e14542de859b09f214242fc809d04da238c01981f511f223ec13d86f104261564434426d88d622c4035830901860284059826d11f217ac13d8869042600bc2ac45f9920a062c47e830b0bf223e20cbc46b014202cc0f98197050622d20cbc16b03e6030c028806b055a14542cd85090a5e065c0f882e88bdb10b423b4559829e01f228ec91d060223d2174c16b016a02cc41781ab049202740f28ab7085a11dc49641738612063c23584cf02ca0ba42f6806b099e063c235816500a205ac2f682ad03e207cc28985ad0a3a038c0a580b3026e05cc417892903f2062c298417381661a2c2ac88f311ca062c0b988ea8bdb11ac05981f303e217b445a42e9899e063c23581650296030c07f816b00a222c403580e3055a1454289859b0b5a142428e813702720ba44808a9312050ba6035816b0936123c482818b057a23f459a82e906fe0272235c18508d6258c4824a9b8496090449049638a4a258c5b18179030a060c0b580a10166029c02884c71286237c48c80c300da092c59f809d0a06141c2de85ad09f2148c2898a9b02020c2418580dd0002037c4948147111a09ec0a58b27042601f443c4b3f830a02d40598ae712ae0ee44a883af08ea259a573c0b501660eac1d6895112ce10fe21f847692c70614151846b120a149448c812d028a02d405980ad014e07a44b1802915ce0e4c59dc967165711344ab4b2984a6247258bc52511ca29e605980ad14f12be61ba836a95ef10b40f54aed86120a0a573c0b5016610dc23b446b96c611ac0c28ad583e624a2563c4c705da1cb255dc8d90772235a235c0b301420a0c0bc81f115120614184846b11e606141808918956b233418088c89513028405980c3017a23245b0886488d72a24096814502f206140b580b501660144235859b0a2a14a446f8a9b82d6029c02884c70202064c06e8a9a95132a245b14aa786122a8e109827a95130a9c5444a9b8296051a544c18316ad29ae49082a7113511ae12481ab00da1424297809d03ca10b4235847712cd239e2638259165905ce071817300da0b1c1538137055a2b3c28e4883966a1dca43fc00d013a2a8c27445398afa14e2417c4c711ce242c03a8aa68f0b1e14463430183660c023e2c39311dd1e16163891c8dfb06cc11c46f1847e033434588f7049623f418a82828d1701c42638227041917e61d48b0b1212173e12d84748b032b9c04e4543808e08a40d981d28a63242c16389208a4b01d417b43778296053c2f5886e8603131c03a8225041d0b0e0d88ac6855b038c0804299858e07f20fbc3eb03bb0f3c1f141c181ae07020ebc4c70306096418141c194ea126c247831b055a0af20cbc0b30e9905c603681fc828b04640e3806102e2065c16187930382129415f8a750936123c26285b10b6e17142d285430a620ddc0a28183057a077413a81f6828b046414c81c700c2065c1618793038212941098a7500e60144267849b091e131c0a28a6f16aa03940b482290106149415e82e503ae0c0411f8b0f03e62b5448581ab151114960cb8299038e04640b882c3099e01cc263814514de03940b4822901ba01843c982bf0382129426285b10b8a150c1bb85b70b4a14c41098a75054601440ee82ab03ee09b42928893119a234c036817705da04045a682008a4b13142d785d10b9e0c2c53544c396ba02721bbc4c70ee62cc437e42c394ea01cc267849b091e13340bc8aad1692149415b4299832e0464039829902f229bc556802506ed0a660b88833023229d40cb8073038e0184267849b091e13340e08793095a0a6415e81dd05ee08d413584c30b6e169429881f68533133c266818303ae097c12c8234832f05c408c81c700c216040cb82990f260afc16182ab0306075c471825903e6239a161cb2b11ca20cc53a849b091e131c15e88eb167e17d4473826f15f21dcc37e85b10586171457b45f580e6133c263825704f6028406681450b6729bc07281688533046453a81710b022cac03981c70936123c2638179028a2ab4474819f033a16cc15e88eb167e086c14c88e68b670c6c15588e703e6238a0cbc119038201cc2638179028a067c3e2879d032e1c9a2c0c119038e153c0e98a750936123c01281b115320af22b5c26f0621153e03984cf098e004c0258047028e05240bc81688a4b0af417b823901ae0c8c156429984ae09ea0b8c525094a07d408c81c700c2131c57c85b30b6a157414c81710f260afc37886fd0a9b0bb418642998a4a129457c85b30b6a15740fa81bf023229d403981c700c2063c0bc829914de2ab40128377165615340e183110dfa2ca4191890a8a9b046403981bf02f22ab4537802506ee131c03081c714ea0a6434586a7032e0afc3584525837e046403981c102f229bc55680250e4e070c36d8377899e1334263823d04760bc612a82108533) (q (ReplayFast.packedGroup 6 0x23cc09e80e3115123ce1638918806b052c23581730a4a2b242f6816b00a217e429b809d0f8a043c0bf817b006a14142df85330a360abc099891912922a9c5638adb042623ca56dc0b50142029c266808d0126005c024839307412a9e2f58ac691e711ac0b98525159207f40d488f2929302b40598173055e17e42358525159217b40b580510a6e02743e2810f014205fc48c8aa7006a0f544a448bb8936123c53b8a43056d1f162f685f902e611ac05a80b3015a029c55d839306a60cfc45d410f82e614943e2810f08d605cc2928ac90bda05ac02885f90a6e027428285bf0a66146c15780a101660b1c09b800703fa084c13f48e5872a0e3a087c3f7021d22860d488e482070144081410f88d60b940c688df029a043c4464035914217e401a8abb08d605cc2928ac90bda05ac0288537013a14142df8533058e2bb40fe821315b52bb62fc803515760b1c23581730a4a2b242f6816b00a214dc04e85090b36155415780a1016602b40d285250a6e07a41518aed05f12b6e15780a1016609fa553c051013a14242cd85550a0e16b42b485050b7e14cc1ba833706d610b40f581ed034a0a8c0fe8aa705f12b1e454888d10f2038c0a88136957705cc292846b156b051453cc0d1118d0e26226838892230b1451748a182e6224629287c587ee24622b2c2e7032514de1258b28806b17b42fc846b02e61494564816b016a02cc05680a700a20de41c7839307322a4c1ca8035123a24441298353013900d619a802900690d4e28385ad0ad20cd4014805106ea2bdc1b5403588d605cc2928ac90bda05ac028824b013a141c2d68569016602b401a817f15ee14da01ac46b02e6149456485ed02d60144125809d0a0616f42b287c511aa00d41ba83528f8b092c2f6846b02e6149456480510f8a0624461894b14f221e23e2c24b0bda11ac0b98525159201443e288a110c2224453cc03515d11f1623581730a4a2b242f6816b00a2092c04e85070b5a144c28185bd09ee02cc05687c5117600d41ba80648f8b0ab43c2c2a303d117b62fc83af07ee259a2a9cb37128605f446f452f956624da237c1af035a28ba1c0c24b058e0024005813d0702080a157c2af07ee24a2157c0b5016611d415781730bc211bc2a981730a4a17840cb82af08d62b240b58051099e132c26387850bda02742978507115a233419785ad058e1dcc2b4844d0f8917b61d685ec8a5f05fc15781730bc214940cb855308d62b240b58051013a14242cd85550a5e246416382f9054629e40fa88f28aa70abc2a9878591c205fc4b3455380a211ac0b982af0bc214940cb846f159205ac2a98785089a17b404e85070b5a15a43e2c5ed016a029c02884690a6e05fc46c83b90726235c19a833f06d60dd446a4537816a029c028895707720e4c4a88335067e14da2a9cac90232154c3c2c8cd0d3f05fc48c455382d6028405382c709b2154c34f85330b7e141404e85ed8bda0ebc0bf891e8e770ee44ab469f84de08022a9c4c70f1a0eb41ee83df013a14142df851b0a6615b410182010016001c0d781ad0426085c1c28137145e0e540a58093105911be59b894288cf05cc292890f08d62b2405a80a700a200cc0d4800d03fe0cd42268b40855f09d40b980b5016611d42f084cb099e063c19782710a4a065c23584cd098e11bc23388c7123a1a7c11a81b102e614942358785118e05ac05980ad00a207a449c82a3055e0be4455873b0aa5119e0b980b5016602b405381f508ce07a458b8b3d005206c422687c488cf11ac0b98525159205ac0288467013a14242cd85550a0616f429182a305f2118408c87b70266064a237c46b02e61494564816b00a222e44a38467013a07d428388eb08de16b453c889f0a260a8c1564a8995b6254c1d589589137250c0c4889e8d3f0c2c163869e88df23ac49782af14f1065e54d8245121d05ce05a80b308ea05cc0c3819703c7078c128825311f9078e484824f128d065e0cb896703c605cc0c3819708d624144a188c308de2464163889b12c70eb41d7891f923e255a44dc46f123206ac23588c300d605ac05a80a700a2027428285070b7e16b42998569040611344ab83b90726254419a833f086214de57c894a88df02cc05384c7042206cc0f888f283c705cc0bd81970186237a0b9c19702e622a20cbc17308d6126c24784c70316062415e889f1122225c0f981f1113622541808899058e17e4455819703c611a439a419782e6062444b81f3113617e423588910316227c0f8889506022264163819700d6093c0bf8893018605ac028846f1156125c24784c704061e6429984430b7e0ee428288a5075a0272237c18902e617e423088aa832f02cc05384c7034a06ac108889882e705cc0cb853708de2b1a2f6c3ad075e2aea237c46b0a5e07c40f982a7049e05ac05a80b300a201ac4b188cf15122ad40d582c705f2154c2aa85ad0b3614b423781e50bda23824b1c1f302fe258c49b832312512c9e226890e958f02cc07f8173166e2b1a29bc1730a6e2c9c59bc17f0316234a593c0b301fe05cc29b8ac68b5317142d4848c958f250c57a88de8a6f0c240cb817308d614bc29b8963814202cc0f98283125114de03582a7049e05ac05080b300a205fc15685150b3614dc0f981f1119e2ad413d81ab058e239610981fc8e7716b428982ac8a5f230c0bf88ac85d3) (ReplayFast.packedGroup 6 0xa9c0824097866a11bc446852f000b025c03581750009025e05e8096800b259c12683b912a20ebc03b8051013a140c2de84f9000a24a44ae8a930762218c43c400587720e344b38951075e0934028809d0a0616f427b85070b5a15a4002803504ae1de2002c96712a20ebc0288905086200141b5488d88de246403b82f7120a223456a438d877225441ba894b071a2572446c03504aa1de63c0895c88df0cd44b3895708de030c06280bd11be24a443c831b12861a2c48c844d058e131c0318778911324144b38497091e131c4a88887888621b621887988d170954345446f92ae11bc297c94308d711ac482852f0bc111ae56a8035098e0964235830288df0cd44b383ad00d601440ba8253013a14142df851b0a6621b42928919089a0b1c2378203000e04da436c33512ce0eb4035817500a2094c04e85050b7e14cc482886d1232113416381ab040521b6482833512ce0eb4035817500a2094c04e886d15a921f62258a2e90db01d428285bf09d2140c2de84f900d6014426382550d160834108887904260694017837b8a6e01f41bd813182620032431c21711ca14da430c7810636236a3c0c0770f011f1606683a68f030ec406d835386a60e4a39dc46108ca2b8c099867c8d3f13d44a345ed9212154e0f9892c8a6f00bc040436f818603141b788d8866b0cd412d8265125213be0f9890488d70c5449b443f818a02f4436436f86362492157c4c700ea084400e84cf099a131c03a820d042202e40d982ae86a7007c05c4339842a00ea19acb2112b90abe067823c82e7131c03a8261042200a41de839282bf0edc047c26108e900d605980b508d600d405e808f10c623045498475157504be2928918811f023c0bf895d021f02d405083c8812f21e4549895c811f00d406280c302e6233c0478ab311a1023e01a80c3017a219446d8a9311b205cc29288cd0bf2238422684c711a6023c16383390f1a23541bd839d0f01023e01a80c3017a219446d8a9311b205cc29288cd0bf2238422680c5119e025c2358ac911a60b1c46f81891126038c04788c9036208b455e408f80a200cc0d484ef040500d60b9846b016a02cc01a808f117a0ee421f8aba811f00d423581730a4a2b240b580b501660144087808f02f605f40bf836f02be027428285bf0a3614cc2b68335087e0cd41dc8919055e04bc071813d058e250a157c8ab055e251a19ac8a3122624f4157c0e3058e04f2047c3f7011d00160028064825f227c45283810711023e0b98525011e02cc05a803506de13d412682af15662432047c5f902e60abc01a815f021e11ac2928ac902d6014404e808f156613d41a9812f077211ac0b98525159205ac028809d0a0a16fc2b6810f066a0e244994335816a02b419a4353806a24c2097c1730a4a2432047c5050b7e15b4299851b159205ac047813b0272002448c82c7127a251c1dc8389127d023e0b580a1014e052c48c8537025e24f446983b9029a053c49f888710e211340228387072a023a097c4c7058e04bc1a9878c8a6f23844a38a85058e084c09e800703f9043e01a846b02e61494564816b016a02cc028810f02f605f40bf894306de24640af82c7013a14142df851b0a6617e44a883b912ce22a429b80e3026d14de4ab846f87de0b1c22683df040620e426c846e86df0dbc125824d127a10fc4a3436f8a4a243c489843f0a6d0cd619a836e88cf14dc44a410f87ee043a097c14b11ae05340a7888910e617ac54188a111d9043e01a846b02e61494564816b00a2131c48c815f025e063427a824d013a140c28385bd0b5a148c289810f1152218446f410f88d605cc2928ac9006a057c0b58051123204bc0c684f5049a027428285bf0a66052c099810f12a104be0b9803502be149448c846b159205ac028818712860b1c125809d025e14142df851b0a6617e409b8007040625444b3835387722caa0afc95115ce1cea097c14b02e6149401a8919030e250c12582c708d62b240b58051013a14142df85330bf225444b3810f91be0ee40a6814f12ae223443c844d1506084c100403588d605cc2928ac902d601442fc85ed006a231c45987c5049a027201ac0350bf205cc29284c702be04bc087878d08ce062c487894706a6113449f446782be04bc263810f0f1a154c235811b0319043e1fb815f0aa617b423581730a4a2b240b58051021e119c04e410f821e057c34f410f82be04c4087415f806a057a097c12f0aa600d42f685f908d605cc2928ac902d6014443e809d08ce062c44ac90f049a251a233c1730a4a11ac0c6846709e921f61fb869f8a0e16b428985030b7a148c2a982af02e611ac0b58051098e063455988d10d3e21860c98ab105591a7e4548553806a03fc0c3889a86a711ac0b98525159217b40b58051006a17e44a3890f049a027405a80b3015a029c1c98353067e24ea097c035025e043c0afc18f0aa5043e087818b02bd119e126891882bf043c157852f02e5043e0a580350bda17e4157846b02e61494564816b00a2243c4a388d3049a05340a7809d110e21c428285eb150616fc475821309d214cc23340358bda17e4157846b02e61494564816b016602b402882e50a6e027428285bf0a3614cc3e2810f02f605fc47980350d3e04dc48c800701c2038c0fe887d042622ec0af88950432218234fc1730a4a0b1c34f48f39592)))) (q (q (ReplayFast.packedGroup 6 0x8e22fbc90b04be20ba2eec1e5124e24a41da851c88d707cc587446783e623da04cc1e3013213d2129cb19049223e20f2c02f006a079402e852504ae094c1d4846708ea11ac34f83ad055a036c05c846d0c1d11ae01784f71291119e1d4825706ca0eac15687810b9e2a22156c5f712a9094e0f28257006a094c0ba88f3063623bc1bb425383ca095c292805d005e01ac096803500a2133c2638253110e0c6c181830706120a8c158846709ea11ac126809d0a0e16b428982ad01b61e0405c80710c1e059422685dd11b2053c43a446b806a245c466889901b6038c05c852700e2053c435446780d60144233846b049a027428385ad0a260ab41d988a2855b014415688a6910f094c0f282570a4a01740178035078211d454089410d3e036c3c08a8301710f0644383c1129225041d9893c88d70f044b083b312a5119e48b83b312250f061db83c1129d094e01a825308ce1004235446784a60794292802f00d6014427a846b076a0eec48b8955049a027446d894b0a09094e0f282570a4a00bc035803500a2094c23a8467013a14142df856d12622a12129c1e50a4a01ac0288b1f08ce02741298941076a250a129c5050b7e15b458f81e50a4a00bc0358253000a0ed41dd855311b62552542c90f12821a7c3c088db127d2a0e4a3893e9503149401780350802252626389511232259c1dc8948926314142df856d03ca149401a88e988020016017806b12ce246400288db12ad228e15688a291b70cec1c442538a4a094c48c437782ea250a0f2c03503ca0ddc1d485cf04b213d41d783ad15e21e0454486099442255a1bbc1e5098e096401a8303062a29fc01783770c12240c06d87810172240427a80750c1e113447b460983ca00bc1bb84f5098e096401a8303062a29fc3048931126a0ee406d8933017201d4307844d121918261bb81e5098e096401a8303062a29fc0178497091e0d942e784f5088610c449a860901b602e21bbc1e506360ddc0b68963076a236a468c03504b2131c1818315063623421bbc1e509ea131c12c803506060c5447d803503ca09642638303062a0c2418d806b00a2094404e850303e216f446888e90a460ddc0c9496382da237a0f2c1e5128200d451d8942928f01d4593860e87031a7c47e8497091e0d944a341e5806a07941d48401070113de1d4851c87030e044b1896687030ea42e741e583ca14740178497091e0ed41df83c30aa6221c4a3890283cb24140f285cf03c600bc2638a8306ca0ee41c084f712930b1c595878c89ef017c01a838392ba246406d8948870305d40358051013a14142df856d0a66146c01784c712c213dc54080db058e06ac1c083830be204ec0fe839500f6052c109809310f52a0e0178497091e110c4a8809712cd07964a681e303ca2544296c3b312b9079624b848f06ca110c482817500d6014404e85070b5a14b405b80ab005e131c4b384310f160b1c179891915ae07924a6c3b712b9252e2df856c929301d412a80b8871f01dc1c7468b91ee1a2c43449478886025e2188461102900be04b8035005e100249dc941147a234a479c12d098e05b453e88d305620c1a430c25910c123be51e831b128123b603b839291af29fc05c402f805e025c1da894111ae249c2f088e583e6240a46bc035016e131c0178097076a250418183151269091e46c852711490266123825111f100be04b8035005e030c04c8af1147a235651088d6917b0a9c446c44d0e69221e1da83bf129d026604b803501320ff2432c05d04ae02e204cc097077602623e2c95512c211343e24833919e28f4493482d8ace28f4466868b10c9159e43b868b122d0dae48e868b10f5026601780bd018a026404b8051076a154c4aa892710ee0cec3458917035216fc2b3806308ca0daa0d4c51b0a6615b40d447c586ca125c24784c7110e240a019c033120500be04b8035154a00ba2fbc07707260cfc00f838f099a095c3c087c5017100be04b8035005e0ea4200438586161dca101c36507562a244aa8b2104b609942b4420183e624020d7c1af080104160ba806b020906be1df83c312a500be04b8035080200bc125806b02ea014404e85050b7e146c299856d111a06a404b83b512a906b605280b704fd06a6163824b02ea01ac26383df07ba0e042268385040617dc1008395000e06a40d781ad0426136409b814b00f628bc4168833008e025245dc3c31143099423a45958b2a171444fc5d309b522561e185ce911b025c01a84010aa70ed41e18960805f025c017852f806a2a92017c097006a0e342978097005e094e129851d806a1002129c52502630ed448b402f8a3a094c0ba80970aa600bc098487394422532433c035144223fa2b4c90103e62492098c035026223e40d2837b816e10020d2c075098e08440d98afa826300d420083b5006707cc493402f80ea01ac028809d012e00d4263825506021a2c1068211042606940178a21129a14142df84e90a0616f427c806b00a223b4439803306f500be0358051013a14142df84e90a0616f427c802f006607c44808869067604c2017c5050b7e13a428185bd09f201ac02888ef10ce0cec0178131826201f22a9c0351476245a28ec097071a1472297ca211511147648e807505ee24242a984f7923a01d417b890903e21472237c245049e23e21c6c035066b0f0c200410581c6) (ReplayFast.packedGroup 6 0xd40a480dd004a29d418081fd080200cc0f1802f01a201cc53a8301098e00d40a4802501ba07f41b58b0883fb131c05b821103f900ce01988a1006600d4200803305d20bdc0398035098e052400d802706d623fc1b98435120d0dae0f9802f12510bde01a840102790ba601988a100660ba419d802f060211d413082f70ad10cee00280350802002a180c03501860314562843e85ef0cec1d5806f08de00d4028809d0a0a16fc27482f51612131c03980350292039406e80510356003401881f311090bd6233890a85d300cc450802f01a3001417a4033898e02dc055803501a2052401283b7016200cc0f5843712bd065e54d8197121500ce01783b70065034600283b7118100be0028145006a131c04980d111721a7c0398149004e00bc22682af927e0e4c1d88940805f03440178255121d03460688035080203440028035055e01dc1c9802714de230a157c09301a200140a28035027a025c12a82479676246204bc4cf098e025a0f2c005156903460f280b70162024c29280d114ea131c05580350292009406e8aa1029609b424d848f16be0a8c15b8779014a02dc002814514860a0c18482ad055e113412342af9156149c47042ad9132149c46640d1800a051401a88c1118e1e0406841e583ca09b605b80ab000a051401a84c7076a154c1dd88c112aa052422680250422245a0f2c0b7006a1de4002800b0126078c05b80ab028a00d4263826d14ea052401280dd042207f406180bd1232079422688d9155a21d2136c005028a231c45880d1060207c445741fd875200140a2805104da01b404e85070b5a144c156844d120207f445242ad80a222ac0fe890884db0ea405b80ab00a2018c47b889900de0a9c04e8acd15f9080e226889883fb0a9c08041e591c22ab443d41a5923a10c447b413d800a230a05dc24f11ed025e0398aa10292006c07280b9019a035c0b4402f800a00d426388b9121e01cc0174093963e173a031c005006a131c45f8915005f2b4c0a4400b82ee22a453a88c2800b00d401780050176030c062800b012610fc467892700e22a4c1b7809709ea17dc49183b3055e018c485409784ce0edc54e88d68127002c00280c311a1002e04b809300161a7c01a802f000a031405e813d10e22a4c49f8063889a018c3e6412f91fa1a7c24b848f088624f42188814812f024c163802f000a131c03187768127001406280c30126001405e80c3105a04bc00280bd0d16030c416800b06d600d40178097034a254402f8382834b125c24783650862110c3038382812f00d40178005018a02f4005813d092e123c1d98443012e254209ec497091e131c493894112c2159c163878d12ba113423489550f160ee41dd82ad0885002e00583b70b9e001406280c3012720cc494400b800a02f406280bb005e00d42638927128221dc2b3825b058e01c42f78b1f017100160f280050016024c27a85e1011e07cc5854093801600141d48aea801700140f2802f099e132c263800b027a023c04981a5058e1e342368967147a0cbc470830b0edd069600284f7128504f6002813d04ca292a09ec005075200d40af813d0126177400581e5005e00d426784cb098e0b1c0d28a3d065e1dbc18588d4834b13bc2ee413d812617740058005075200d409e815f87fa250a09ec0050756079401782c7027a14bc101413d83f2133c26684c712ae2a4c11c8879042e1a8209dc2e904d9002e00281e50016023c09d83af075a13dc48f413b923a01d417b81f31211024e00284f712b9023e55b892c80170014005838d1231002e1d4808e800b07942ee846b000900261dc8442800b17740f2802f00d600d4028860f02be14940cb809d0a0a16fc28d85330ada069423b80050276250434f893d077224fc4a3844d07120e1c004800b072a04e40ff814b0426085c43880cf012504ee1e081970c1e01ac26382c70f1a17c409e813b105e001c070814b03fa084c10b82150736147422688731291001623b81a50c1e01ac02885dd03ca057c2928197013a14142df856d0a0616f427c802f000a250434f88db127e01dc54983b110c621c2002c477034a183c03580510bba07940af8525032e027428285bf0ada00bc01a82c7105e0014474451d911e21ec47a804b0a3920be263878d08c2258223bc15f0a4a00bc23b83c11226246c02e843d06e111de23b815f006a14942f6c401123111de0af8525122e243c0d2860f00d601442ee81e5032e027428285bf0ada00161da8004834b183c03580510bba07940af8525032e027428285bf0a66146c13281a50bda25041db8477086e25122f6c265005e01ac26382c70be204f409d800701c2052c0fe8213042e0854590888b10ee23c4450804b014a02320d2c2650a4a245c1db8477086e246a0afc15f105e219c482415f82be17741b281a50bda0b1c0f988fc8bdb123c24b844303ca00bc263878d0f1611a42f6451d819e02320d2c5dd105e23dc0d2851d1209069605b81a4905f07cc2ee415f82be183e0ba816d12760dda0afc15f0c1e079454d85dd005e01ac02884c7013a14142df851b0a6607cc47e82c70be204f409d8007029607f41098217042a21a457788e282bf1774307815f08cd183e47285dc855f097c15745f78bc223e449684cf092e123c26684c706ca10c422188150f1607c42fb81f9089a07ec49286c71526)) (q (ReplayFast.packedGroup 6 0x6bc42a8901027a0af445282a704da245409ac135042109b64ac84c7058e118439a413d835e001409e8854835f0fdc0d7424b889a220a0d7c49b091e06bc15e823f005e02cc05384c70496084409a8032849724641638035098e0bdc39a423f8bf200ba100c4c70e6a1cb41be872a83fb04740b141e581fe226a0d7c02f031200cc0d2c115126d057e163888c826b034c00e812e81770f3c51a402f898e00bc03a82550422007405d80d3025f0054033410d8896034616284d9145d02ee04b80330127036c1da80b881031604040402f892e123c263802f012605140ba8377127e23f4487869f14421134221893d025e10c409a87988127024c45c88950015024e44a8376805f00bc0498145017603440d2810d02bd0696304849b091e0af40868365034a100401a410d877e04320d2c2c7098e1cd422681af12cd034605d8093028a123c0028497098e110c068884f127e23f449e869f00b2034c218844d025e1e64099867d15ba019a068c48f0126125c22180bb028a126c01782bd098e0b1c0688901114a256457982a70e65034605d8093028a126c247802f057a034420083b5058e131c0d2878d0e5a11340fe8908834b0b1c0d281e5120607f615388a683cb029405884cd098e1cd41be872b02620e8a0d2c005098e211c41f88bd10b902ee04981450936123c01782bd121e245447b8899054e02ec5108918826300f403340bb923a20d424b848f098e244c22181a50e661d6c3b48061858a0f7c1ee84d910f900d648282a7115100ce0028858805f00d401781450176044401a802f028a04c40f28a21017600cc4a18a2106ca051456481fd123e0b1c51084c7075a11342f9878d0352237c2df8505013a02fc030887883fb28844b341e5817604442478497088602ec26784c703ca24fc47e893d0d3e0e04218844d0f3204cc56f867c83cb07f420080d0828b29e408c4131806a00bc05d8131027b04544994131891e00bc24b8035017604345108443076a131c09888fd127a1a7c218844d025e1e640998ae10cf904c616387c515e104362968957128603464b382c7089a222205dc005092e123c2638847109e215442e82c7089a2164510844310da214a017c02f022202665ad8096805f00bc2e74097800a215a01ac0350bd9018601e80d300b6019a01ac131123100ce019824b049223f2019c0bb121d00be01780a504b60a0a017c4cb0786133c1968005022a2162002c4c7006a00bc030800504c60c0c183830905460ac401980d1063629f404c83bb012d034600285e1005d00ce002802f00661782062c0b9078624a2019c02f000a00d42638263060e0ac4292831b021a13d2002c02f006a131c002807701a229d40a48027072602dc1dd8303060e2bd418482a3013100160178035098e03440398149004a2b2c26380d100e600d40a48013004a29d4019802f000a051406284f505d204345568aab0076074c10d410d80c200140a284eb089a0432062c02f006a29d4263826706060c1c57a830905460cd404cc4c700e600d40a480dd1542052c53a88a90a4e237a030c02f00c2031404c85e1005e01840628099006a131c131830705620a8c18183090a4a01dc18d81e51542052409e814b01ba0ab412684f483cb00d4030802f018a08fc04c40c5805e00d406180c510c20c0204cc06100ee00d4263803301a205240138393016e0ea41de809904d901860178005028a00d426382010a4a098c181830706120a8c158806106de03140398aa102920c040a580dd06360ab4031c44d09e901860178201006a131c131830705560c0c29284cf0996018c0f28aa100c20abe0cf833280c3131c0f28035005e0c1c030831b0f25079600281e51166090445a825396b62302031c02f040200d42638263060e0aac181805d00a2133c265825300e62a840a480dd027a0ccc0d080b907520abc04e806d00de018a157c02f006a131c13183070546014428385ad0a2604040178035098e098c18382ab000a2d1a09ec4c700e600d40a480dd004a2a840a5802f04c60c1c15882a306060c24292805d00a20c6c04b82ad014a0ea40368a87013a04f44494253805e080401a823f898e098c18382ab000a22da100c02f0936123c10080c514ea0c040ebc1d711ce0c5415c40c5818a030c01780050bce22b2100c02f006a126c24784c7040208fc181830706120a8c157807314ea2a840a48af50572052c01280dd062a084412982ac855f131c0178035047e0c0c00288b104862ce445a4201840200bc002814508c613d2100c005028a00cc01780d104da097c13382e909ea0bd4226820084db131c0398035029203740128aa1029629d4017805106060c1c57a821106120a8c156806d013a140c28385bd0b5a148c28981930202224a068c0d1006700bc00280350936123c263825906060c1c18a8b45057100be0028035098e00cc45c80730292009c15780050066051401788fd0a4a243c226869f048f22ec4a1413d80a2141c2d685130f0a0402017c02f006607cc4904033806601dc01a84c7048e001401a813d0802230a123c149004e0e4c1d883bb12b904f61dd813c83fb10044ab4033806607f42928247006a09b42004247800a091c0a2433b92320bde22689668407080c45542e9924a242c226892c83fb00140fe800b04da0cea0fec02f0066078c06884c700e6) (q (ReplayFast.packedGroup 6 0x133404c832d056e17d453b823b019a0a0a04cc0d700ba00bc096810d038e2d7c00a802514de028403380d70a4a001442a88490132113442e410d81ae095c09a80d3021904d606b8257012e036c086c2bf0505035e0178073098e04340bc8149004a035c088c4c705e1035e017810d14ea126c24782bd000a0444263807302f20524009801b01ae2ab409681c714ea04d403381fc835306a409d4195832a22720fec005109904d6191812302760014266884710aa20fc42482a706fa113409a885d16b60e8a0f2c90d089a24e2086c02f14ea126c24782bd021a01640698067035f00fc03984cf098e1db20d4c37d0269065615388fa826b04d439c413d839228aa08ac05300aa225a086c12d038e01cc00284c710aa026442e844d10920954108802514de00d60c28858805f00bc2928035028a09942398437118903461298144806b0434497810d01a200d2088c1af109d04360868035005e126c24781a9027a048c08882b7032a045449c419584ca2c6c49b413d806a06a409e8194835300d40afc15f0065045608a8932827b00bc01a81a901ae095c09e8282835300d409183f7126d04f60028323109904360178035000a14944248123121900d6017852500ba001426784cd006a0434427893f1242243c123869f089a04f406a8067007e010401e8add046a086c42f862a827b2504086c4cb099e00d4197802f0a4a131c086892511b2245418582c70ee6255c45d846112b1043601780350996133c197813d021a224416381e501aa0174033410d805e00d40d485250996133c19783f7122e0b1c49488df061604320d4c02f04ca2c840d441e5899a131c01f803d15ba010c42f83a50c9a19441be864a835300bc58e88a0827b1494002884b006622ec09e4035806a00bc0d480d304ae133c265828302520cb20d4ca41012d00d601782570066034c01a8282818b0eb44b3403581a6095c29284cf099613341968035018a08ec13f40c581a60174098403580ba0afc53b402f806a22c401788b5018a23020c4c07514590316002884101aa07bc56088ae806b00d4062892f01a30014091884e818b00d4017893f00d6234c0b680c5165e24bc49088d3018e23f402a8243013a14142df85330d3e00144278059128203540c48067121e004406841898486001442784cf035611340ff8213042e21c40fe8ae481a3035402c84cf099a131c5608067002a00f411e820e818b250c1e18559080100d601a80c5147a24d401a80c5147a03420afca3d012d04d61768200822b131c163824a820b0f7c1ee8a2e81a3048c04b40c5826a00d2030c123006500d6062802f099e126c24784cb065e00d4030892512b22364185895703120af40af4061806a02cc05384cb099e00bc19780c5098e01840c48105041a023c11480d11196233c0f788c881a3126c24782bd01a20c2c08a815f88c22cf208ac90903de23d2068c49b091e0af447c8837125a29ac06884611669034609d83dd07be131c0688b3c820b126c24782bd0996133c197846f098e045408288cb119a238444982a702bd041609d83dd07be05d403584c70616031c59e837f0406014c04e85090b3615540d4844d089620d447b82a7020a1ca425b8910835305d4484891d054e1bc208ac4c705d214c44414061805e0184494410d898e0bdc3b94035805e031401a8901124a04544ab81a90219045649288d90616256426584cf065e131c48a82c708c21dca01ac02f006a045403081e50219034622580d10e5107960d48401076a240a0d4c40100ea131c05b83b5041a08a40f788f080c300bc062806100660696064803d1489018626584cf065e059446f84c70616259c41c8879029e195432480610cb104564948401076a249a086c37b011f01d426784cd098e2aa410640358996133c017832f018a09a40478035027a01640868071019202e41da83bf122e0b1c08a410d806a28ec01780c50996133c197808f02ca043401a8401058e0efc08ac7c5129d043623784c7123a20d447b88cd10d60154185814f022a1954324865907d60f7c086413d800a131c42e8849108611341638384811f11bc26382e911f2242c298808f125a17cc3c6877305de06a449485bf0a5628845898922826b069401940c5805e04d41308a8d099a133c03a8261098e083410881b3047a007400280c5078602e4064813d10950316062813d0192253405c413d800a139c42340c5800a212c06480c4826b17e409a4035806a241209ac135066a255a09ac135027a063451e81a5824624da0cac4cf0996048c195418d947a00ca09ec135076e2c2409a83b7080200d208ac17500d6242c43588cd029e030418581950cb21954294837f098500d602a84cb099e00bc197846f02ea01ac263803312320b1c494811511be0c2c063877306fe0274284859b0aaa1bc40d28034822b132c267832f0936123c09e813b022a0af209ec4cf0936123c26582b5065604ea09ac33512b900be263802f014e02cc09a85f9028a084400a8005108228fc4604135805e02cc0538005098e04f4427818d026a243a0c6c13d047e2cbc34f81e3005e23f4287893f000a213c0b580a1015a11340f2818d166e04c402a8005109e01ac43880bf013a14142df853300ce07fc020821911d50636002884f031a06be091892e827b00bc05980a7000a126c24784c7047e) (ReplayFast.packedGroup 6 0x114e16c84528a9312bc25f453f88160cc229ec351066114de29b82d3065a120424484bf14d20a7a29bc5470b6e0a7c24284be8a6714cc24384830b2a113a299c28507c30fac1f042bb87e20aec508453188be1034227452f85c6116c04582388a5b0c8c2d0452b81e20a7a294c07100e6067c0b045238ae20f6a28ec29d060216ec25f451b895a1432277c45909ad08ce0388075047208cc22c84ee8a330b4c2a3451585120a7220dc4bf083616da289c5b114ce08fa287c4b30a1b1294260450986fa0f82283c0f102cd141613684f308f1140e16a845089ef102c19644ef802200840ec43a987521142276c28b149913ae12e81b703d506ee0248090837306e40dd84a28497134c2658295094606ec52a41a780aa069c12542cf83060b3c0a044e9896a1372273c25504fd13962058a2a89b30cd426aca29097d13264408a18898711ec246c4f30b6d11de5a983e288df085c03e863902e111b613181e888d71054233c4bd0945021e13c82df08b6021c11c40958852115c22c809482130604075810888c7114417281f903c90a1617885d90af20b54230844f0902136a13ec285014609f2229c2fb051e079221fc08b02d110de204832c886b0bd42ec4421895209b220fc273083b09b420dc4f308fd10061f5840287bf09b416a845487bb118422943c385ca08021e0c0fd07ad0efe209841100550eae16d84d687530b54136439f85160b321cdcb4b0b2d0e4e0fb857707232d2c25f438d84be0b3c59643898026074a1c2cabf09f10d1622d83a486870294051847481a7034c021c043148904060bb82a702010c861a283430945061e02d818701710c1619084d686070c0c18282dd07090e1e1f58268870b0a3c52a4139805e04e21c1c28b05910e061d98a5086ff062c1fc437b803a074a11bc2530a8108ce11b84d504650c6e18d80f286ef0ac4185830e8463011c118839f01210dce156837185ea100a15dc2e905590ace159849505750206034808086df02fc574429980da0a621b5c4c714ad035e0b780d6820705bc081436380d214da032c04b03a5014602880648677129c20f413780d604da09cc06b027101f6034807c8203014c080407f80d201fa14fc4a9053d0a76254829c854312a4150429b89520a6a19ac4a708410cc6253841a865b129c20e432b8b6a16aa194c5b50b210c8e2da858a85571714155400d8b5a003218dc5ad0a19092e2de824a8617158c2b043078ac61542180c5630a910bde2b1853e85eb16142c142f18b0a15ea174c5850add0b562d2859885a716942c642538ba2094a168c5d10b250b162cd85288563173426442ad8b961322155c5c3099109b62e484c884d3171c26442538b4e1232006c4ed0019092e272800c848f038c0298aae848701745af423f89522cc210dc07514b902560388094812301c404841e980ba07a2108c077072107ae02e81ea83db01740f6420f80ea0842105c0750415083603a820c840701d41074201898e0b4a084c05b02110236038808c83ff131c16a41e5898e0b420ebc0731435050e0398142828301cc0a0414780e6051a0e0c05f06e100d61bc8034835f001458841a98082291a0cac0d51581064e002885c82bf001442a4149800a214a0a2c00510a104ee002884a826b00144244131800a211a097c0051089048e00288428233001441f4111800a20ea086c0051081042e002884e81bb001442d40d18426074a055c547013b169429e409988b608d2049c42306c5019e2be855680c70cc42698328806b002c24d848f006a29d40eb40358016096401a8b510016131c5688306806b002c01a8a7f00ce034c0318075025e0442031c0670016123c24d80350572061c18d84970126018c49b8a21112a110c27a8119099e0594085885f0e7619c2049c00b14fe034c09840638016123c24d80350572061c53f831b04b2133c24b84cd02ca018c5108895088613d40a2844d11ee23344358913029e10c42ef866f01260df41d1866280c70344005825900c602ac23a833a80c7002c18d809900c6233204cc00b00ce123c24d80350572061c53f825901a60c6c4b1806f120a246443c80550492053c05f8a8680cf07f401ac00b098e096418a874d060500be2de8518801700d4499800b006a24ba005c02f14ea00d40338179025a126c24782b7038e002c29284c700e6052400d802503d209940f2400b805e04b424d848f14ea00d415b81c709960264267832b02760dfc03384c700e605e40a480dd155a01bc2668115032a11bc0d483a3147a002c44e81010a2a166c284809d125203044374067806a07f401781af00b204340508066821b00bc0d7805900e6133c2638aa1029203940b480c900cd00d601a812302bd00d600281c1000a04d404c810d0a4a065c017812914ea00144258b01107e210c0bb830b006a001453a883f00a601bc550814b032614a42cd8509013a0ea42008858821b001408681c18252213a086c005021a04d60948854821b00bc04c8a750936123c15e84cb099e0cbc094813b025a071c1bf806f08de29d408a8073000a131c423884b160220fc42182a702ee0c2c04e85030a0e16f42d685230a26035c41e80e5161a051a06bc0df0201026606b805d005e29d4039849b091e131c04c8179029200945af82b70646070204cc0d704ae149402e802f14ea133c24d848f0996))))) (q (q (q (ReplayFast.packedGroup 6 0xfac1f986728ba31c141f687108b4b127424985a48b9f02241ae83a68b9b01dc1b4802b067e0e9c0ae83d68b972954100825f041517262e4863707de1c422e4c3eb07e618d22e3c76107d61d622e2c5c50f4a0fb43d945c587d60fc43d145c38fd20fb440445ad8916024a2d3c65507d6195a1eec3d701e212fc1ee85b08b4b079c221452185ba0f5c078815d097e29542d882870a41168617281fe8b3712941348a5f07ae03c42d284fa8127297c191829f01260cea2cbc34d09a9165624884ab106212fc0df822e81270d3404945938b26199c1f886788b270fd41f987ec8a6314c441145918b221c141fa86368b230fc41f98632878704b41e141f383e6082a2c6c2bf00d111ce1f5847289e313c425f44d589aa14fa29ac26b0a691616527853e8afb067c0b441f3882607ca2b3c469096a136a2b1c2890b35158605b80290415155e09681fe87bb299c54783dd053915562b082f88aa30734215c42b143114e60e6828915fd11be263846e8a6b063c188453389520402293c1cd0a3f0a2414d4517868e1552288c2d9051e0bec1004501851214021bbc2ef06ed14060df829a89f712a426044ed898e0a3c235447385120f3c5174471881610ce527832c88570a242be441d881615421fec3b107910fe65a1829d05121cc21f4c22f097d0f762448454878303dc0154299853220521cfc4b714e10e6e21a840286f723b41d883a686d30d741e04367800a180a1b1c59708550d3e25884c0864b0954107431b804a009c10780b711d90c26096839e860b03c414e42f989720bbc26e42cf94c20e0a160c4a909d9019e12080670ba90a662328a1e85070adc075c18101d6050a13dc57d0989097606f8718849f2a3c122c59f08f1090625a8562846310dc23d81ef086508be2ca85b0843711a424641f588c212320f9c1b3085107c62308a1e83c30d7c0efc1d1085106de176809a82ef00142f1417184ea10720a0c39b07b9040e0db825d041d040644084c48003091400040ed898e155a06fc4610a65035e1e783e881a30fac1f240bd830a050a01bc0370b85014e02980d6815f131c0a38027153e02d447681830015027e19f83d6812703c41eb407d81e20a82034c28f056901462308478809f12dc26d401f8b5a11fa00eca9700a1006e0db821a801f03b4536400d88e202dc2394005800a02c404f83c900b602c405683fd134d001e00f80b111d90016003800500b202c405683ff12e90016003800d0b22006c0938093001e001402e80b1015a0fe44f3400583e6007428f800503e202ba00ec1f306ea001404f801d141208c44f7822d060900761ba80050482164c0f989ea801f0dd405e800f130609044c3400f86ea017400789e904822782007c15300d2030c018804f001e007406f851109f6034403e40df82de030c01880df01ae040c0f081df06ce0da443f40bd80ba0a6400280bd0b2607d205ec00503e207cc057c5931399024e1ba805d138626cc4e4824103e226ba033cb4b0989006e02c801b000e25ba00dc05f00ba001c2c689dd140207c412089d0801b017c006800713f1003609385670b22017c14189bb0a4e26e400685a7045e0c92006c05f00ba26c4018897d017a003400d84fd00fa084c1bd81f11359006e006805f00b6266c06f80310635003602f897d00b6266c06f805d136200c405780ad013e006c0a5858502820b0404989bf02ee093c15381010a2e07c403389ad05f20c2413d8213044a00344db4093803602b40a082c1015e027c02f8315059e26dc551800d80ba017c4d881ab049202f4034804f003e003c0b885350a72003428081f106c626b41ca834f138e024c4e045278ace0a0c02f805d03e626c2141c007050617142b342838b8e001c2b3859100be017402d89f913c6268c06f828306120c542d085268b8f001c2b3859100be01740a5815313c626142e285eb03e227522e2c05f00ba278c0f989ec864b017c02c814906490dee007837a860b02bc04f830504f5170e0a980bf00fd159e02c805f0ace25ca2dfc4250b7b12741eb448d898a123423c45938b260c961418305864a0c122dac4b1097d16b624684c48b5700e410b808086730ce409a45a7815e027c13f4035806a057a2d2c485053916861538a068b3712fc2ccc2530b5d1646058809f00b216442cc83c912d116662c880b1013e016409083c912dd165e2248447081e10a22c9c0af013e112422c827e86df01ac1b745918b2604842c8433188120cc22c9c0b1013e164c1e489988b2b299c15045938162027c02f8593079226522c9c375000e264c224805d1316108c0f889888b2302c404f85910792263a2c8c05f07aa001c2c6c9f90b170dd44f94241884609022c2c585135205444be458582a605344bd4583895a136a2c0c45b01160e9a2bec5b10af7299c14d457987d629c22b7c275062107d602e805912d6272c0fa89da846f08dc14d456d8a320a6a2b4c2e50579159e05880ad07fd0eae26383aa8ac7119426d4561861a156618585da887f0b8c21f452194ce0a72141c0af013e0a0a28fc05d00b225dc14cc9e903e2275a120c00f003a0762003c0b1013e0f22001c49d094206f2000c2c7042e000c09b8001000e0902001c5210a3e14e427f8299000601f22abc08d08df0b7426b4241848211ba2aac3490945154e1b0804b0851154613682d5089d) (ReplayFast.packedGroup 6 0xd4e03b83528c130f34049460783ee180e0cf80f90bef04b40b1410587d617042b982ab0ba612dc59981f7020a0b9409682870401120e1f581e514aa0b940968a710906288a2d1c461096e09cc2d145f58556156c2b5433b869a0cea270c2e509c1168e2d184da8be711842f8c4b7099108860e682208b9f102c22845cd88c2114228cc1c90a31172e1b483550a0d146628f851909ed15b62b684f68b4309cc50b85a1061914b6296847e8a0709b420585028a2f0ef428b88ec88e3129c23845a189e6157a1c9c4b10725166e13a801e87770eec1c7459584e2007a2c6c46107c115f62b983e285f3118417c457b84e611ea2a1c4b908c21326155889e88cf0a24264439786fa0e5a065c16302ce032c048445f881e119a206c2b106020a6c24284c086bf115c00b808906be0dea154c28909660aa200cc073003207fa0adc50703c901162718044821301cc01085ca800f001c084835b02b506ee07c8a630376059a18cc0f707ad0976206845f08a10426084800702b715842ae851b0e4e1c64383837d04b9042602284e3008a115c16e80f9033e0f5c0b48163093a128404288311582056c084812b0a860c640f2415b857e056a2b0c71d03ea1c7a2aec3f107d61c0a0ffc20103fe01d4283455780e601d40ff453385ba141c015813f0b9514c636581f70d85141e14a8297005513b61f88402899312a4526447d87e20fac3a4437b86f60e92231c0cf079109561f8837284130df406f4007800e0824254825508c611f426483f107cf0f9c13644e9896e118426d44c986b61f9a23ec4a907d60b7413685c105aa28742b984c888c7001c1ad8209095217bc1b94255800e0d6c12a820887bb11842c143b7881a11a423184e8800f13b41db82090952001c40c846107ba12dc26d85d30bae0aac279847d07e209c435b43dd8952206423087dd0d7a0fc40aec26d09e60fa2003c00708ae01141d2808910321184271861102ba0f743af44ed84960822264c46109b61384240848305ca114451181f90aad0ede10483b704ab12b412a84a90bde0402245c0f90af90ede003820908ae01141d284e3091607d4044807108ae182c0ae83b70bea1d72245c3eb05ba12b425f85b10b5e299c2ba8a1d09be0b941828a23025a0804250859a860b0f34245830488f304b410043e984e211f21e0c2fb0b190ede24e841308220f041eb421994ce0f2a104c21903ea118452c84b70ffd07ce1db83c882bb01c4288845302ba07cc1eb820907a509561f484be82b7144422982fb02b607cc12a806287d316dc1f3c4f300a10f8626184c48433001c406821910490d1e0e1829a843312a410c835b068d08661f084a904320d1a1f0c4a909c601141a3c7eb07da040210cc4ad08ae0e9425f85b709e6027c410840f106217d43b1854308a5027e2328478808b115c2374007800e027c022821903ea1b2a10cc37901bd082e23084b909b5001e022809f000e0b7425483790432082c2e0857304da0b5406883e1025a121c241845514e207e42d0421987d6082e23083dd091a1d7a003c007051e0b7425484c709c6135c22b838f042202dc01483470692082c25181e509560b9410c8a70860b0c141eb429f8eae0fb43a5409f808a027c2308007053e0f7625c8a58853f12343b242818af6174a003c453000e0e3c2b08210800f0d6c22b80070a22114c09f81f3014602dc10488ed068e0f242e6409f85ba131c14086c5053e1ae41f6809e853f115c14ec4e309ad0a0614082dd013f12a41588301098e138c14f84d70512115c14e821101e20d1c04f429f895209b416a84c706f2138c26b845704220d1c19f859b0a6213b43b2428185ba131c10c421f85ba14ec2ae830d06220b940c781e502d207e403c821e84330de427184d708ae179c1c782110b8a12b405b80a5077a005c1a3833f08c209cc048828107ae0f744bf80f104320fa2110c4a904d209b452f809d053e088403c85068797070c28f436b896613ea14cc1cd04f712b42f9422f87e60fc43324045808a08bc40c824b89520fac1b9422f808a20920ebc33f042103b61f583ca808b1324022853307d603963648811039a09ec3fb404589920114117845706b60b640eb83d701e203b41ad83d708ae001c24f84130692172c47680e5016a0ec42e6814283af115c1ad82d9000e0ee403b8379079a124c24e84a107a210a4476836b016e02d41d883bd025a075c0f985cf03ca0f4c17281b1088613142d882990aea0fac1f3404589920114117c2110bde0d1c19f859a81db03b4214404588ae0d6c02288ed068e0d241eb842901e203b60df822e808b0d6c22b83b1074e0e2c052800700ee17c41eb80f1008a1654076808d01ee0574125802a8be30d6c22b83b1074e029424e85f10851132626485208be7131451585b1091215ea290c6cf103a07343fe827b84f612c42448a2a8993203425485f30a420e3c10887eb016e00a41f6820b08a613243b1452188ae14844768029002e0d240e988308a43115c256835b016e02941d881f3074e114c3b185f5093a0f5c2908045011917d61448457106206fc13d45f38d9e1ef4139801e8be3011c27180ec845f08bc26245ef87e20fac3f245ed87e60fac33845e78bce0fb41f587ec8bcf203c1f887e68bc703e41eb45df897a105c25145dd90260fac40f45d98bb2203c1f786788bb3)) (q (ReplayFast.packedGroup 6 0x2b41ff805f00b60a24599848d08ba04f412982a708622692129c05f00ba016c4f2899d085e0f64129413d8962017c02e86010886103c203813d0bfd0dc62da85af143a02c405683ff06e216d42d78a1d00ba016c599848d05ca0acc23085e886e30174599847713bd0ca61b383290956001425f85fd0b720fac1b84487800a17ea0fbc13303ed121602f805912e610c44bc448385160b2a23cc45d091911de02d82a7133d11ae533828b060a094a204c5cf037e07e411a432988d61872118c4090ba617542eb8589065213cc118447388b216f421443e184e20f82235c1f50c3511a6045834483c3116c0f0444b88ae20c21f1c45907c50e4626383908883254c27a83b9001510d6201843509bd0c0e25382aa81530fb4134407780e201dc1d240a7820e0ae200cc2dd00e601d405380a906060062064c0c9012110de2ae85d0883f10441ac8424800303040004237895a08da1f1c413039e109a0ffc0b5071e002a09fc02b027e07fa10ec1fb043900ee09d803b0221076e14581da87b70d641e883d6879b0f343c483ed0efd0f361f583f10ef90f1e039807514a90f0e269816886a701dc1a941db85da0b2a097c13b0016076c097421789ae16cc0b2403b952a00ec10b8134871300941c44353867e00aa12fc25f041d0ce61a9868c83b7076c19c4391805200945368a99016a0c3e476800a846f12dc11b426384c607aa089c2ed061d03be09f80ef0226058a1a7c4bd069e128a1b4c1c3047d0d4e37981fb0e4d0d3e148829300550cee1da83c6833305a40b3819914d903a604583a281cf039c07484a281ff12b407f42cf847e0bb4167432b8a261312178c08302c90a962308a58852f102c29e422183f20882137c7f1048b0df440b4237896a201a110c37908a9086e36c81cd0e49082e224844084030ef41a941098b120912080c57d0b8103fe25b84b90ea9024e25b83cf08ee136a003c0930202001c08486190c2e03fc250881f051e1d8425982870e36147407883d70b8612842e540ff800e024c080881f095a202416e87fb097e12b42d885af143a03fc1e184de81ff287440e8a8f076e206c2b88575095a12941e780d707b6137c2c1844b05ca16a40f282a5003603fc3b041018126001c080810907d62042084c0070126040440080070126040441484b109f61c82080c1f502010416252834e8203001c04987230952040414787670bba150a080c093000e1c8c25482dd10261774178880281270414143828f0126040438e88250d9e1d8c0e6829b060216ec50c4101821204042058093020a0a3c25382010d2e1b142b183cf0d7d08060e6855482130404049833a8203024c082871f0da20a3c3b284b90415024e0498105051e0404100810907d61d742a886c882130414049810104020a3c14384a705620c0414d81cd021108060808093020a128436d881907d60802080c093094e1c9c08087168127024c082828f0442086c1374221820a024c205828f050e129c25682210d0e1a1434083cf0b31088604984ad0c65024e2058105051e0a1c25382dd0442024c34e86c30d9612ec1e7832b0aee180c298409385ba129c0828287051e102c11084a1046e0a5c14a8092846f1bac38784bb0e320f3c19585770c0d0886110840b020a0a3c25382370d3a1b0c25d84730d9508de110840b020a0a5c14a82870942129c049c1cd012609a41f586150c22179c1b4802b06aa178a110c41f0e3104161108105046e0f321b5c3ed0fd508de1c882368417073410542378442041436881cd101e1ffc1e7836b0eca12ec11b436b820a0dac11086d1039a114c00d83c1097a208c21b85870acd08de20584a7046d0dae110810506d60f3641280070a410dae1b58391864608821b5c1050da21efc2d187fe85e30f3c156839f05e20b9423c83e281ff12f42b88a1d079e0f6c26f80ff0ad10886082871d0442041419dc6890e1612c43194221820a1c7a084c36b0d350416084821b020904061f58100843712b41f584c082130424082822104de114c00d83c1097a086c3648815039a10242a48a290659086e25684e5039a086c3634323895a0c8a110c1f50e2d04260828109095a08843648323881604f2110c109039a09ec08241098442041416e8109094e131c2f287170e1204042ae832306d213142d78a1d0ace1c5423585df0a650c8e25683cd09260e442ea8b3305ca079400d82bd097e03fc29185ae84430884082826f84de129c19186c90d2a102c14485630a3a0f34078859707ad0c8e13781cd09ca09bc29c875c8443041434386f70dc628642db821f89e6285a100c4a7039a09a41918a5f05420a6c078848906760f5a082c21f07d6129c16e810504d217042b9848303f208040968531144607341e684870b59080625382ab0ba60b7410082e5073e137c3618485044104161f584a70e4e1c3c20582ad05e2041450a441f87d6129c346841f0dfd087e10f86cb10321fe42058719039a18243af845303f2006c1e084bd102e11a431b85668c1312dc105c40b0512082c25385d30baa18242d4421f8e321b2c0e680f9043d09be25884b30ea1087e40c86cb0f7209bc10f832309ed18de54884508aab15542624633838a13922b1c4b30ac516662cc8a188aab28a427b44c1894e1302177c2ef08c2155211bc289046d182e25b83cf08ee137a044c08902d1) (q (ReplayFast.packedGroup 6 0x13c60d280d30479100622383e2864b1164173c4e3146d049e09383ff0a1d04e609c850a824f049c25984bf01f20b9c192842f037e165a192c7a51696129405487b285cf12cc25f85b905ea03e4173842f037e10ac20086f685cf12cc2e2850c824f12cc25f85b1151e299c2c481270f3e1eec205853f09ee0a5c1a681bf0f4a08842934127824e12cc28683eb0f69049e25981270a1a0fac37b41ef83de0f2c17343238392147a154c4c516961294261851b0646168a0f7c4b30a3e13c40f782a881fb08ec192823c81ef03f407b83be8b7b10bc22580fd01ee12141df45b387e6146a2d3c1c9038a1a0a2c7c4a50556168c2c782990985149e37c85270d59155e2c882aa8a4706fc1a68220898718bc29186e4896b169c32e41a185be0682118c4b5046111ae26784c2869f10441a7402f82ea00ba0adc55702b511a62c484a50532102c29f86930d1e0d34258846a844315b4110846885cf0b9c3534127898a16c453385890816049c29f45ad87d60fcc336458f8c4a0fcc34b41f185da07c2117c22f0b1e0fd43f5458781f2121a16bc1f905ad04061e78100889f161c1fa844e8b4f0fac32f45a38ec20fcc321459984a206ac22684f48633127418c83be8b2f10ac37c458f845e19da077c2e301dd161e33683ed0cc1113e1f787e286af04b403c8178869f0d5c22741eb89d607aa025c047009605a215cc3590571095e1f885f083d707ac12b82348573103c1b0834e84c70d0c0f9414f893e124415c82b7029e098a0d1c0a5016a068a1cfc2ed073d122e170848a8b0b04ac02183d68ab3006c1e042bd851e0bec003851108a603ac15e403b806a00ea1a7c3d3069d0a0e14782fb05061442149c3ef0ab1029e14980a68b0713142db84f300a21f4a101c2e30116059202ec46100b906e60dc82028afb0fcc28645358c7a0fbc3a1451581462922182c51f0a2a06fc0788534824f0d3418281268a6b10fc29a82f08adb0b8c2b64545893a12842a2400f801e058a2a6c2e509750016002854c841f00141074059800a01621a7c005069d0efe00283be82b700140ad413f800a04fa1a9c00506a5141e00285068173001405c402b800a00aa1e9c00507a515ce0c8856a883b0df420e4037800a022c21f858108d200dc0b345718166028413f80228abb157427b456d88b6022c11d405d89e6017423d455d8aba163a2a9c3610aa60f5a2b4c0db10c9159e078851c895f0a2c257456588b228da178c2e30116116c11e41a183420bc20d8c45706b616fa0a7c4130362109a000c14f0001158e4c081531379157617b821c8ab304cc305455185b607922a6c3d307ad130e26685250471114625f85b1151e130c10a84508a93036c1e4454589a6110a2a1c4a70b09101e203834d087914f61a681bf087914e63bf83f30c9503060e4856c81030304040414d829a044a26bc2f3166510361798a64841f03d407d802a81930fb41074063898e0322000c175000100ee555803a80470afc0314019804600620c0c181151504fe16e813e874712a4206412f898e04ba00cc01100310cf61dc833d07450c7625284a90e310c4e189831d09ad14ce003845b08dd14c6393871d0e2e0fac082870c8a470fcc134424183ce06f2118c46504620902290c2730a2712dc176854d0ab2137a080c3ef02660402261c4c3097d142607885f68a07103c22544ff84ea11fa27ec45b075513ee23084651055042623081090a7d13d60368b1487cb0fb41f244e787e605c217ec03d02550b4e0e484a904da0ac4169830105f913960e684db8b12299c17ec2fd065912be2578afe89a70c8452844c18096011c0b344bb895228e2243c2e302c50af600d82bc87cb0df414283e4887b116421444358a8a0f2a162c34d06f211a2074c45b01d10ad624f84910569089e066822709cd036606c81f2848f10f40f5408385c6020c0b441378dca1a5c0e6876081c70bcc21a402f81c613f427c84ff159e00bc16282470aca04da242c457090901ce038807302f112161ad807688f301c403a84d109a608ea20ec4a7083911de22d8a36836f08fc533855b059e06dc163830c88bb01d4039828f05ad0f8623083e0889f115c212442f86b616f4225440988121e241f9864c88130fbc1f5864e87ff169c1f983ef0f650f660cf80f9087d0e161f883f50c9d0dae2f7836b1019077e22c836103bd0dc620981cf08950d9e2f6867707de203219dc45906b6022c1bd80f907b50ca60e481c30d990bf6244829a857b12f415e42cd851607ec16642c983920caa02ec26b00b90a9e0e4827a851b115c1ad842484c3116421340c9899e133411a812e807b00f40644253861e0cfc005424f85e60a34164420f879e14220e5c261041d07061d981c08337070c0e2872282f30b840b24177815e043209ec26b08fd049e25485628187118408484f680c7066c17e80628163072c11f40ad857e067c031405f87de0aaa02ec40b05a60b54204832c80b7093c2274059809a0d4a029c4a70a0500de0bc807301b22ae2018c037070a014a00ec0d5067500160bb832906ce121c00e8005091a117409e401d84a60d9c2438371016202b41ff8121024e11e4002805d00b601642468031133a26d44b6801d131900c602f805b086212144e289a5132e0076061805300620072129c32906ce121c2da85af143a001425884a50162) (ReplayFast.packedGroup 6 0x3f20f6c36d04cd077e22c8413039e10a20ddc49d03be0f4a0d8c1b108260a320d8c34f041e06c20aec46502b9042613e8449139d008e17d8023097a0a0a02dc109058a016a0ccc1c9038a1a1a0c0c199078904fe2a38541013a2c141118357090504e611b84de8113208c1f887f081070ee419e83a480b304fc0dd8059055101d6230853080e301d4038823880d3069456080d5074d003e07c8082800b0bec034400380ba04e41ec805d033e0174003805d05c2106426285b10b5e162450e80030482003c29f834d0009003e29884e50d4e1b0426b869a800b178c00784930932127425080b50bf2134c1054003827213142d8858900ba01cc1708181037e0904044829f069a003c00280b307ae08340f68002853f0cc429f82910dad090607c805c830313dc2988299030104e60b481bf04f605a40df82410989049e5a185090905017605884c5024e0a7c16f85b700ba04e2093c4c50b62299c29882af0646049a157c6450a0214c214fc4c50b6e13cc0288291098a16c4533853106461a6a148c4c50b62162414c8531081613dc256846108a109e613c83eb07de18a213cc6c507e6189a09cc13904a7075c0df827a827304e437084b303ae06fc25f82418b621624117c4f70a6104e60eb81bf02720fd40eb81bf098a16c42c4833506a209ec31841d783ae006419041f18b6216ec5338753061604da0ebc51b054e16420ddc13f096900de17180368313105c0c4405987d601620c0c6a7095e1b5a0b4c15b00320a9c26285b905ea1234230881d09da1fba0adc4c50b6e13cc0a7c0510a6104e614f850c82571564229401b84e2088a00cc01b003204ac207843d08b206e417184f1078a138c04b8564825704e426285b114ce2d2c09541398a36001c09c412f814a0d0c2a2412b894a146c1e6843706d20cfa00cc01b037212b425f85b100321294155836b0b8a07c41e64019800e00641b3836106b2100407740f785c20afc157400f801e0f5a053c49d01ee0f5a011c4530a2213ac011401b814e006c0f7812f08b209e40ad836300860afc07c819f0b0e0604095412f814e07bc00382e1057e03e40cf816302d2060417e40eb80160c540fe40a7803609ac129851a804703ac159401b83de053c25e81b905c2006c22c823502b6040c15f802301f2067c0538a6d090d00f608181cb0885006e0dc82e10702006c1b184d1055d006e0f7814f0372001c17080f9033e14a40b4803d081e075c09782b9003606220dcc1390a3506261488240803712f400d820d031206e405b8544829f07bc11782e1029e116411a815b057e111c081826107c6097c15a414f870208bc0f78007088e0e142688363029e0b840c081ba870b08bc1708381055d08be0068381088e146c11784611409053e0a7842687030afc0f7c38103dd056e22c82e1098e056a189c3f10a35056e51b847906ce0d641b080ef040e08d4189815a81df141c1e9802b07aa03ba19fc33f07e20fac35b4381896612fc2db84f30a1a01441b54367887a03dc239433f8d8a02a435c4321895a113c286431b84ea0c6a065c4c101950c6e13886b2863303c406742eb8b5a142a14fc481053d0b360f2818314a906661fe83a48123066404880a114d90aa61f987e0853f129c2194179864e05e2133c38b0695094e117858d0b2506b6266800b04a6099a0b7c1ad0a9104660b6816f021a29d408c41fb80f6088a0e0c1c103f60e02133c3a7071d07ee21c832083b7099c58341bd93f2162c4b7419d816e2c0a0a6c48506b60c62067c0cf085d04e609c813f87e20fb41fa866a827312d42d983ef0fc1033e242835b08ae0f6c1bd8047000a0dc404680a5019e23b452d40e9870a14e202cc3ef07da197a026c2f10a5e160407481b300ea013419f8059027e0c6a09bc1db029a2d0a093c4a5098a2d2c13483ef0eb902c609380b10b361cfa079c3e3039e081c21d81bc80bb116c02e40b18162146c14f8127098a16c453384a501e604dc15483f307d618fa07dc485085e112c07a80fb077d04de07c8007085e06fc09b83eb0dca08fc39741378dc608fc39640f3890a0d6c2d88a6716960dc419d8305041e03c4208844b037e0a8426140b1833a146c09384c50b6216bc5a5858f000e03cc0a580b106cd03ce1f585c7026e1552058c75314ce101437386990e620fe416680b103f603841c180f305d604e2202c4690dc50d9e39e84690db9067628d829f024e0672154c64107de1d5a0cec2a9095a06742e343058a4611ca14fc12703df146c23e829e824f0d9c09383050a6212cc25f85b114ce16bc2a581ef07961ac21b3c127060a14c425984bf0b62299c28f81bf051214740788367000e143c217822e86cf049c18283670a62165c25984bf0b760c2c00384050cf61b4c2b9881c880b12cc25f85b905ea0a64367862b07e606442024597896612fc2d88a670b5e152c0f74367824e165a182c127060a0d9c28745978a621f04280c4b3097e16c45338322860b049c2598501097e16c42dd8a670616165c18285308b2f049c1b5850e8a03049c3de8127096612fc2dc82f509da14043d34527885e0d6c1b8852383a20012280c127096612fc2d88a670a62106c135850105e1067625f85b1151e162426a4083833a020a26ac40b09aa148c27b42d7850e0b5a285c80907de19d2093c127096612fc2d78a1d05f1)))) (q (q (ReplayFast.packedGroup 6 0x14d4134409b86761a4413887470b1a1d1204cc4a901521d0a04bc5830fa90256155855b0add023e14280c880772a3c01d40898e3e14c41f08688810302040e68273044612a404482a102a605642fa40898602299c158855b02ae15aa040c1cd095214ec17b809d14be157c150856b02aa0ac203bc795098a1e542528b4b00ee1024134407796961e5403b8789094a02a43bf833b0b2a1a8a03bc7950f220a9c377402188c2013a008c021002208cc0e9406184560004277405b8d520bb4359405780aa274a01ac4610069003e171808b001e15b2022c4a90869007e02d801f008a015c138841b090214b4196401f80b6015c022801f04ea09ec341405b840e09d403080570392016a030c0450962106a02dc1c50d09015e105801f008b075418d8055021100ee2cf83e88073277c01c89dd076a0f2201cca5313bd00d6205805a804f09c40e2855c801f059c0fc83088003125c0f0845900020984212800f073a015a007c4cf001e291406980a3011e08e2007c027001600ec16181fc8003131c19d839508b2084c0008103001e073c11284230452097c0e58345074e078c1bc83b9032a06bc56c814502ee04ec0888193075e00e43078080801f131c0008103099e126c24b848f0932116408684f1001e08f401a80278732025a007c39d012d000624b81e1099e0cec22c80010476025404c839d01a6025a000c4cf092e123c19d8459084601dc000800f04720d141d38b5b07720ec406d81950326052405c856902ee04d412c81310886042c21882c715c5003e0078057032a0632007c33b0426015c2f58a93032a002c0bb81350276048c0af8b2302da031c0c985e1089a0eb400781308003116421180b50002009c18788ed03160e840ca8032800311642118077039e0cec10981d1008a17ac000805702d602d405080b3092e126454981950696002c0af81350276048c1b282470316061c59180c5018e110408a85990261015e0d28096800305f40bf817b091e126c03082b7000101160598423099e0cec1ca845904720d141d38b5b06f206540c98111035e05140bb813500ae0ebc01c824d06de048c52181fc800b044c3cd84c7008a0b6c0448a25000a138a044c09b10561fc440380bb102d0116022867f032e00143e180450cfe1b64044856b0322208a044c72509520aac2ad404582261e6c0038045104e129c41180cd0fe20224415824505750336411882b019a0114413840b0311022602288270fe20d443ec4045808a1fc4044813702261e6c003812703f2026c4158817055a0ba41be8397080e0f7a044c1130f36001c19d8088826f00143e181130f36001c13a8725037e049c0fc809b10560aac15885c10ab60c04168831105420a6c0c780f1091210fc1378454824f044c3cd80070676001439281370f8602242a68126826f001413a87c2824f02243f881130f36001c04d882b10460b740f28725093e0a3c15682b10ed6205c17483010a3e0df429e8a10808b044c3cd80050089044e39280050f86049c1358113047e0b3c52f81f902721fc409b852f027d044e09380050f8604dc089813f84e61b62089c0050f860bb40898383024e2c140df826b09520bc43f881750b81044e0df812703f2085436c81370ada044a093c0050f860bb4186830b0335044e00287c305da04dc1718147027e0c2c1838113031e049a09fc0050f860bb42ed84fb027d066e25480050f860bb418681b70ab6299c3a98b43070603c415881f9037e04dc044856d043610bc413417587da205a0a3c7f114be04e639284a90152205a09bc0050f860bb4392867f026e176c09c413f846e1372002c0050ed620ac06cc4b9054903361f58816815712e41798578813712a4392401b8796070c2a3809d003500160a3879b02ea1c9414584a9033e001405682e501561b642c3812d01360b2c0df830705e2022415840ab8516070c1a38271027d001639281470f3609ac00282770db202ac415400582ea0afc310848b019a089c374827f0ada001406c419787de205a0bac725028e1e6c33f84a9100e040440b4147828e12ac152882a828f114c08cc4eb0781043621484cd0945013e1cd804e812302440a340d9878a111450040638096074a02ac05503360724346405583361b52000c017035a07f400b81ad098e009c014805503b6072c2fc83430216002c09a8a6f0402043412d809702762a4c08880d90002048a02ac175002e06b424b848f00aa065c01a4055802e06b40ba81310326094402a84c7005204ec110800b02be0bfc12f8317075a04d40318123160206ac2268a730232084c27a4221892e123c0cbc3b90886111c06e4175802e06b401380290a4a090c23681e9026a04ec0cb810b001602cc05b826515860de41a98a6f071e064c0d78097028a04341ca8057075e2a4c0ba85ab022106b626381a5148a029406a8a7b0359087622581bf065505a60df8168841f09c4055420d8f92118424687ca8157070c10e80ab06d1082e13a82710d5d04de1858301060e04da0e8c1d1039e00aa103c5a70df6070c35741eb8a2e00220c4c4a70a8611c4136834d037e0b54110410788960062007c055001d03d610381888093077c07c8304801f06ac12484f4800b111c1f1800508b2107c0dd802b01ea041c0cf800f0b09001622383e305be11640e88363084e07ac0248491000a) (ReplayFast.packedGroup 6 0xb40878a3b00b900b61ad802f14b60ee4016404b8006017c025808501620f140cf80f900e6026c21183f71419012e05882e1010a017c0cf80f9000e012c0658389012102160018081890a0d6c053833b000e0204044821d00ed020628d806b87d6004202fc00301f60062001c0b10006056c0ea844900220fdc076832913b1000e02f806b000616cc0fa867a80fb02cc400405f80d6000c2528675098a16c402f801080d70f641fb83c50892283201fc1bd005d00de00383cc8023004401f84c50b6e13cc04084ff0f6d004601f806b000612b4008802f00fa02342988085039214dc22984d901e208141a68351006e1f92046c4c50b62162427b803502d1021629882c90f1901f626285b10b1210640cc84f701ca08ba035c07d00d600fc0088085065606fc00b408183ea00fa035c07d007e13142db84f301020044003806a810b056c01f4081807e13142db84f300220cec04080510fc9020601f84c50b6e13cc040805110190206189803e80fb02ec01f406b80a21e3201fc81900a2167450e84e90ff1006e0df83a2802300fc035801100361dbc32a80930f5501ae01f801b00d618d437680930e1101ae00d803f00d61934334807b84ea144a01fc5610022006c03b87b30cd607c4262880e8037004418e803f003602c43af87b9101e17640c88376807f006c008865504ea18fc17786708037006c339801100361ee400d803f101d002e00580cc807f01ac00886f70ac206442e4853108c2025400883f711ba259428a81a308e9006e2628b4b00221294271801b007e01f403d826907fe09e404082ea80fb004426285b109c6129415584fd00b100fe31a866d0532094c27e86268037004427184c700360b6c277401b80361b1431380b30d79006e26285b709e6004400d8a170ca9006e2d98419098a16dc27987b3007e202c00488088023004400d848d098a16c403e853108ca2054004881100ff072426d407d83ea006a03dc68705221c4a03cc0fb03ad01764fa897106ea27ea00dc80f00361e3c33980930ff1006e02e85d900220bec40c828f0aa207e418e84610752120400d405d8d961c6418e80110bb209a452f815d06d2001415e878e8037176426440118022006c409875f0e32146440c401b80221c643af867300ba1b2c00d807900f61f9c22b835b01f629cc1bd405d802201742c9831d04da13cc028881880bb02d400885d90ebe119c38c401180ba01f400886350ac202cc384407d895a18fc2be875680bb017433687f501662022037c4610f3900fe232857a805f00bc0ad802f007e0a9c04b403f805e056c20c81f500ce1f5c0088009007d01ae25484e6805f1f443ed802f0cb60fcc38084a90556174c274820c805f00bc3bd806f012e1f6c003803500d61f6a037c7db005e1dec003833b00d71f443e382090f9d00be3e8870100de1f6c035833b0f8e1184017406f8d6a083c3ed406b8516030404b405783aa015a024c0b90ac1011e00484468087299c11f8556807f026436f4039895205c2018c3d707b603ba015c005098a16dc27980511009004614484b3085606fc00c8567085d002600484c7081e12f414784a30022117400581ba80230044004815b081e041c0df83a3000e0162008c009098e103c25e828f0946041c22b835b07a2131c25e837b008e074c0f3812f000e0232005c1cf01e900260ad840f098a16c45338107037e002415080f1019e13142d88a670061002601582e3081e041c0e7815b098a16c453381bf097a16dc2798011037600e401f82e308b2103c0218aab047211ac00581730011010e0d280dd0846012201cc40f097a0ae401c84a2807f13142db84f30279004609e8010805700fc242815b098a16c4533840f020e06fc01f835b14e60e2401c835f005601f40f3835b08ae12f4539837b010a103c14683d7093207ac52d81c103e6169201fc15b098a16c4533840f020e06fc11f83cd074500e625082870a560f5a018c1bf047e03a41d1402f89520fc4282402d824206f200ec1c30189005e00c835f029a041a00ac3410692110a009c01301aa2802009ca03034a2914009803f002e00545008125003a0f0c0b08533030a29b200bc9911302052c2b1815102fe050c4d54015948a005c037801514a227f200aca450026005405e89aa802b01ac0d28981148a005402189f7007e26445008125137a02fc19b8ac113a600b40708117003a26841ca803100fe0a8c27c802f034e27c4236803880df0ed4500406d90020e4c40e400f81e2003a035c0c900d612fc25680c880d701b42d8857500d501b6064806f00da050426240cd8376117a035c06b00de183406b86048193187c309806b00de0344311806f0509031e37e823c818b09c40fd4023857e008a05dc4ad097e16dc2798051102102e611f80768127024c12a83f701260e541e2895a8127024c05980b90ba613a44148819094e040205cc0b307e615d418181f71025024e04983f30042100c2bf8a67029614c418c8b42816b03c405040b387e60412049c3f3016604cc0fb80930aee11845a585b50fe502ce08287e6815f09d42c640a3882a07b204ec29501390286242852680c712140d84061815e133426784cb0722018c11682170306153c0ec806103fd027620b80f28137077c182409981361d043a384c51696026204dc09701361d1c2628b4b0952)) (q (ReplayFast.packedGroup 6 0xc03b809707d601bc0274003802a001c04d800500060154238800e800b002400382d9000a140c0128065019d0026003809b0002010400484a90126004e01d800e8013026c02080090026024c2b0807504ad004e04d82b105ee00740094009803e012400482568003001425e8001002a04aa000c001001a11640138457001e00a425483e6805300ac1f8856100ee083c024400d8006023c061800e800300041e282bf07ee27fa000c005097a0034207850306b600a403482bf007e00bc000837107a2028c01e8087079100be15f835b007e15c451d89fb13ea00bc4b8400d8892003415f8056801b00c41ec809b009500160228005088e018c006404180820202025c2d30005011600282310005004e00980608083020c02280848027026c022801280530ee41d0807307890056018800f002a1184254809b0a09002e0058003001e00a41478461094e005404d85c100a628740fc84e10aa1002e01880150952026c16d800f00520aac2e0828f0016174c16883b7000900a60188015013612a415585d30052003a012c025052a06d40d982cd028500d6049801b003e09cc25d402b810602041078042805300ac2748028805713a40204007802a001a014c2f901310056008802b05ba005422d808b0a66138c0bc8071005100560158015000602240078461006a10740364035801e0054001840b094e082403e83cf096e02a42e98a8f0b520b5c2e6402b802a000c0158035001d00ae096802b00da0f94007402b802a000c01583eb094e28c2015c02b07d604b4025800e80570fac096802b00fa02a45a981dc80970df40688a13012900ae29983d909c500a6045853308b60b7410181a102f20c7c02680c70096060200ac4c7064a00441fb800f067600ac04f809d078a029c1be8a0b071e084405680b7005207a400a40ad877a0e3a04ec33b0139027e229800b023100ae19d802b013b0014006c09f001a02b2015c2dd092a0f1c24884590926154c04e802b07aa178a056c3c5085a111c50740a781b20212013c0270031023e00181c9006102261f583ed00d9009e03a8026805f0dd4017403b80220df404740318ac200c40084027814e003c013800500760972013c00f00b2009c0018271014e022400883eb01be08241bc80810a06296c0df816f04c624ac5134031801e00c404940a989d2003a000c503081e121400081d101ce0282011c28b0512008a016c2ed0b41000e001802c80df000c03740578006015a02dc00300b50016001800480ab000c02a40a780060ce2052c0030635027e00184fa8137000c2ec409980061d5204bc0030f0d025600187fe8127000c387409180061dd2046c0030f7d0216001874e8107000c35d408180061c1a03ec0030fbd01e600187a880db000c3f64067800619e2030c0030c59017600186fe80b3000c379405180061baa024c0030da1011e00187648087000c3c1403780061aa2011c0030e6d007e00186c28033000c3464017800618ea009c0030c8d003e29880030022092c41240098006118436d40038006004c00480110006003c00b81bf003213142d88a6700922d2c25283868033003c00c8012801f004c0078023003e13142d88a67000601e40df85b30091007e26285af143a019c1ee867c8033003c001800708a60bec19d80ad044a0062007c0b10006138c007801f008e116400c81bf098a16c4252804305560eac074401f88b2138c26285b114ce2d2c252833b002200640df846f070e0122007c4c50b6e13cc0a780030a36003c00c81bf065600dc02c400f8162011c001c1f50006018433d881d00c201f2001c01f098a16dc2798003001e1444096801100a20184036400f8102018402e8531001e1e5a02ec4c50b5e287403084e900b9003e26285b10ea6299c195800f02d1020626285b709e616c4533800701020144030853106d21b4a040c0610f2e0f84352401f803e02040308531015e1bea040c083098a16c43a98a67001e0204041845b098e0b9a041c4c5169601842528083002202bc05487ee810713142db84f300c201443e0408180c21e5c057877080ff0fb4008404b86aa012a030c2a702b500ce17084c7099a132c030807f046a067c07b832f066606741c6837f02c60474019407f85c201840cf80810116069403f80328103133426380fd07220592030c2e1033e0184265819f098e0b8407b832f033a0dfc019819f05c2132c19780f7066604740b1812d0236071a030c22d00c2059203fc3bb01d500b639184a90059017e519887d099101760fa880280970d74077403187d60082015c1bb0061002e22e828f098e002a00dc7b10dea00ac329804b0f42075c1fa801a8097012c3d687b1098a01742d8404b8f62004c023c04700c500ae3d8802b009602043d6404b8f6212b4015804b0b622a3c3a98a670b121bd414c86ab05c6116c00784d507f60a72015c02b0f41017603f86f48057012c2d88589005e00ac3d682970f5d00ae3d88013009616dc2798009013e00aa025c4c50f61003e11f8b43037e003a020c51b0f6100b641488030bba17ca009c04b00be00b40d48041000602c40e982df046604a402083d30026108c08f83d68097017c01680410096000c0148a45014a03544768a5b037100b600181ef0096033c016845700ba01ce04183b308c50176017800303de0d6c02580cf0242) (q (ReplayFast.packedGroup 3 0x157c003809b04da12a400b856b03221582002c0090026001404b8059096e12a403784c8800b00041768035073e12a400240138012007c01b801909520e7a004c001001a026c1f68009003e020c01b805b003212dc2de84df051606fc140400987d600b403b40058a42024a001c0790026006a000c001002200140018093012a026425480aa80070014008800101fe00242548003002a011c179840d0526174c033875300662c9412782ab025a07e404482030a5e0c9c23b401587d6008400740098ac201441f580e28007000c0008005002200240238049081a08642e94009804612a41e780ff07d6017c00740058022) (ReplayFast.packedGroup 2 0x5006212a4000800b001a003c001833b0142026c07882ab08c20b042cf847b04ea0242001c0010006001c004807b00fe01f2004c005001e000400580970076010a003c03900610016000800500ba12a4000808d00d60dca002c011000a0004003809b0012006421084f3014a11fa004c005043e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20957 : (runProg 6 (evenMask 217) (s20957,get4 s20957 0) p20957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h47 h52 h54 h56 h63 h64 h76 h84 h90 h106 h107 h108 h109 h110 h117 h120 h127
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20957 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5803 u107 107) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1047,(R (R (R Z7761 u28 28) u40 40) u52 52),Z1047,Z1047⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z4494 u100 100)⟩,⟨⟨Z270,Z6112,Z270,Z270⟩,(R Z1232 u120 120),(R u57 Z2939 57),(R Z5193 u90 90)⟩,⟨⟨(R Z514 u12 12),Z6428,(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z1602 u127 127),Z3378,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩,⟨⟨(R u71 Z742 71),(R (R Z6999 u28 28) u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1888,Z3760,(R Z5538 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5843 u112 112) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1101 u30 30) u54 54),(R (R Z2586 u52 52) u54 54),(R Z4704 u124 124)⟩,⟨⟨(R u71 Z320 71),Z6204,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1314 u28 28) u30 30),(R u121 Z2963 121),(R Z5227 u109 109)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z6500,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,Z1643,Z3447,(R (R Z5404 u90 90) u117 117)⟩,⟨⟨Z798,(R (R Z7255 u28 28) u52 52),Z798,Z798⟩,(R Z1971 u110 110),Z3828,(R Z5599 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5968,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1132 7),Z2660,(R Z4959 u112 112)⟩,⟨⟨(R u7 Z337 7),(R Z6276 u40 40),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1447,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5281 u107 107) u117 117)⟩,⟨⟨Z646,(R Z6584 u40 40),Z646,Z646⟩,(R u65 Z1698 65),Z3563,(R Z5443 u100 100)⟩,⟨⟨(R u20 Z866 20),Z7461,(R u20 Z866 20),(R u20 Z866 20)⟩,(R u71 Z2022 71),Z3873,(R Z5639 u117 117)⟩⟩,⟨⟨⟨Z141,Z6036,Z141,Z141⟩,(R u71 Z1171 71),(R u63 (R u56 Z2827 56) 63),Z5006⟩,⟨⟨(R u1 Z392 1),Z6348,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u126 Z1542 126),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z5316 u90 90)⟩,⟨⟨(R Z700 u110 110),(R Z6688 u40 40),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u106 Z1758 106),Z3619,(R Z5488 u112 112)⟩,⟨⟨(R u20 Z922 20),(R Z7607 u40 40),(R u20 Z922 20),(R u20 Z922 20)⟩,(R (R Z2316 u47 47) u61 61),(R Z4240 u117 117),(R (R Z5725 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5817 u109 109) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1060,(R (R Z7810 u40 40) u52 52),Z1060,Z1060⟩,(R u57 Z2509 57),(R Z4632 u109 109)⟩,⟨⟨Z291,Z6144,Z291,Z291⟩,(R u57 Z1239 57),(R u57 Z2946 57),(R (R Z5201 u90 90) u112 112)⟩,⟨⟨(R Z545 u107 107),Z6448,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1606,Z3386,(R (R (R Z5382 u90 90) u107 107) u109 109)⟩,⟨⟨(R u71 Z749 71),(R Z7090 u40 40),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1897,Z3776,(R (R Z5559 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5858 u117 117) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1108,(R Z2611 u122 122),(R Z4930 u112 112)⟩,⟨⟨(R u71 Z325 71),(R Z6224 u47 47),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1363 u28 28),(R u62 (R u57 Z2972 57) 62),(R Z5233 u124 124)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z6524 u47 47),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,Z1653,Z3472,Z5418⟩,⟨⟨(R u1 Z817 1),Z7300,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1977,Z3835,(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5984,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1141 7),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z4966⟩,⟨⟨(R u71 Z361 71),Z6296,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1469 u30 30) u61 61),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z5288 u109 109) u117 117)⟩,⟨⟨(R Z651 u109 109),(R Z6612 u40 40),(R Z651 u109 109),(R Z651 u109 109)⟩,(R u65 Z1704 65),Z3570,(R Z5456 u109 109)⟩,⟨⟨(R u20 Z879 20),(R (R Z7481 u40 40) u52 52),(R u20 Z879 20),(R u20 Z879 20)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3877,(R (R (R Z5676 u100 100) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6052,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1177,(R u63 Z2836 63),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R u65 Z422 65),(R Z6364 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1555,Z3319,(R (R Z5323 u90 90) u117 117)⟩,⟨⟨(R Z704 u110 110),(R Z6743 u40 40),(R Z704 u110 110),(R Z704 u110 110)⟩,Z1770,Z3645,(R Z5499 u117 117)⟩,⟨⟨(R Z964 u84 84),(R (R Z7625 u40 40) u52 52),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R Z2321 u47 47) u61 61),(R Z4354 u117 117),(R Z5732 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5824 u109 109) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1075 u117 117),(R u121 Z2541 121),(R (R Z4642 u109 109) u124 124)⟩,⟨⟨Z296,Z6172,Z296,Z296⟩,(R u121 Z1276 121),(R u121 Z2955 121),(R Z5210 u100 100)⟩,⟨⟨(R u76 Z577 76),Z6464,(R u76 Z577 76),(R u76 Z577 76)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3424,(R (R (R Z5390 u90 90) u109 109) u112 112)⟩,⟨⟨Z774,(R (R Z7135 u28 28) u52 52),Z774,Z774⟩,(R (R Z1922 u109 109) u117 117),Z3787,(R Z5566 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5894,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1121,Z2632,(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R u71 Z329 71),Z6244,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1384,(R u57 Z3021 57),(R Z5243 u117 117)⟩,⟨⟨Z606,(R Z6544 u28 28),Z606,Z606⟩,Z1657,Z3512,Z5425⟩,⟨⟨(R u65 Z840 65),Z7416,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2007 71),Z3859,(R (R Z5623 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6000,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),(R (R Z2741 u54 54) u61 61),(R Z4975 u117 117)⟩,⟨⟨(R u71 Z365 71),(R Z6312 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1495,(R u126 Z3201 126),(R (R Z5296 u112 112) u124 124)⟩,⟨⟨Z657,(R Z6644 u47 47),Z657,Z657⟩,Z1724,Z3596,(R (R Z5473 u107 107) u109 109)⟩,⟨⟨Z909,(R (R Z7526 u28 28) u40 40),Z909,Z909⟩,(R u121 (R u106 Z2117 106) 121),Z3881,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6068,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u56 (R u20 Z1195 20) 56),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z440,(R Z6384 u40 40),Z440,Z440⟩,(R u63 Z1562 63),Z3333,(R (R Z5336 u90 90) u117 117)⟩,⟨⟨(R u7 Z713 7),(R (R Z6845 u28 28) u47 47),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1816 u100 100) u107 107),Z3716,Z5515⟩,⟨⟨(R u20 Z973 20),(R (R Z7739 u28 28) u52 52),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u62 Z2362 62),(R Z4392 u109 109),(R Z5745 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1082,Z2560,(R Z4652 u112 112)⟩,⟨⟨(R u7 Z306 7),Z6188,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1296,(R u121 Z2959 121),Z5216⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z6484 u47 47),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,Z1639,Z3441,(R (R (R Z5395 u90 90) u109 109) u124 124)⟩,⟨⟨(R u76 Z785 76),(R (R Z7165 u40 40) u52 52),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1951,Z3806,(R Z5577 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5942 u47 47),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1126,Z2647,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u71 Z333 71),Z6260,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1391,(R u63 (R u57 Z3031 57) 63),(R Z5261 u112 112)⟩,⟨⟨Z621,(R Z6568 u28 28),Z621,Z621⟩,(R u1 Z1666 1),Z3524,Z5432⟩,⟨⟨(R u65 Z854 65),Z7437,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2016 71),Z3863,(R (R Z5630 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6020 u47 47),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),(R u126 Z2816 126),(R Z4987 u117 117)⟩,⟨⟨(R u71 Z369 71),Z6328,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u126 Z1530 126),(R u63 Z3229 63),(R Z5305 u124 124)⟩,⟨⟨Z670,Z6672,Z670,Z670⟩,(R u106 Z1746 106),Z3614,(R Z5482 u109 109)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z7564 u47 47) u52 52),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2204,Z3885,(R (R Z5700 u100 100) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z6092 u47 47),Z247,Z247⟩,Z1222,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z6408,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,Z1574,Z3372,(R (R Z5345 u90 90) u112 112)⟩,⟨⟨(R u71 Z733 71),(R Z6882 u47 47),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1871,Z3738,(R (R Z5528 u100 100) u117 117)⟩,⟨⟨Z1023,(R (R Z7749 u28 28) u40 40),Z1023,Z1023⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z4455 u117 117),(R (R (R Z5794 u107 107) u109 109) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5805 u107 107) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,(R (R (R Z7766 u28 28) u47 47) u52 52),Z1049,Z1049⟩,(R (R (R (R Z2475 u40 40) u44 44) u47 47) u64 64),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z287,Z6124,Z287,Z287⟩,(R (R Z1233 u84 84) u120 120),(R u57 Z2940 57),(R Z5195 u90 90)⟩,⟨⟨(R Z515 u12 12),(R Z6432 u40 40),(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z1603 u127 127),Z3382,(R (R Z5365 u90 90) u109 109)⟩,⟨⟨(R u71 Z745 71),(R Z7011 u40 40),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1893,Z3762,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5845 u112 112) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1102 u30 30) u54 54),Z2602,(R (R Z4715 u117 117) u124 124)⟩,⟨⟨(R u71 Z321 71),Z6208,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1341,(R (R u121 Z2964 121) u122 122),(R Z5228 u112 112)⟩,⟨⟨(R u76 Z589 76),Z6508,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1649,Z3469,(R (R Z5406 u90 90) u124 124)⟩,⟨⟨(R Z808 u112 112),(R Z7273 u40 40),(R Z808 u112 112),(R Z808 u112 112)⟩,(R Z1974 u110 110),Z3829,(R Z5600 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5972,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1135 7),Z2665,Z4960⟩,⟨⟨(R u7 Z339 7),(R Z6284 u47 47),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1458,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5283 u107 107) u124 124)⟩,⟨⟨(R Z647 u109 109),(R Z6592 u47 47),(R Z647 u109 109),(R Z647 u109 109)⟩,(R u65 Z1700 65),Z3564,(R (R Z5446 u100 100) u109 109)⟩,⟨⟨(R u20 Z875 20),(R Z7463 u40 40),(R u20 Z875 20),(R u20 Z875 20)⟩,(R u71 Z2023 71),Z3874,(R Z5645 u124 124)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6040,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u71 Z1172 71),(R u56 Z2828 56),Z5007⟩,⟨⟨(R u1 Z398 1),Z6352,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u126 Z1546 126),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z5319 u90 90) u109 109)⟩,⟨⟨(R Z701 u110 110),(R (R Z6704 u47 47) u52 52),(R Z701 u110 110),(R Z701 u110 110)⟩,(R Z1761 u100 100),Z3620,(R (R Z5490 u112 112) u117 117)⟩,⟨⟨(R u20 Z926 20),(R Z7613 u40 40),(R u20 Z926 20),(R u20 Z926 20)⟩,(R (R Z2318 u47 47) u61 61),(R (R Z4266 u90 90) u100 100),(R Z5726 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5818 u109 109) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),(R (R Z7834 u40 40) u47 47),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u57 Z2512 57),(R (R Z4634 u109 109) u117 117)⟩,⟨⟨Z293,(R Z6152 u40 40),Z293,Z293⟩,(R u57 Z1242 57),(R u57 Z2947 57),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R u76 Z574 76),Z6452,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1614,Z3412,(R (R (R Z5383 u90 90) u107 107) u112 112)⟩,⟨⟨(R u71 Z751 71),(R Z7102 u40 40),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1898,Z3778,(R Z5561 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5864 u117 117) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1113,(R Z2612 u122 122),(R Z4933 u117 117)⟩,⟨⟨(R u71 Z326 71),Z6232,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1372,Z3018,(R Z5238 u107 107)⟩,⟨⟨(R u76 Z593 76),Z6529,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1654,Z3500,Z5420⟩,⟨⟨(R u1 Z823 1),(R (R Z7360 u28 28) u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1990 7),Z3837,(R (R Z5617 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5988,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1143 7),Z2731,Z4968⟩,⟨⟨(R u71 Z362 71),Z6300,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1470 u30 30) u61 61),(R u126 Z3195 126),(R (R Z5290 u109 109) u124 124)⟩,⟨⟨Z652,(R Z6620 u47 47),Z652,Z652⟩,Z1706,Z3572,(R Z5457 u112 112)⟩,⟨⟨Z881,(R Z7496 u40 40),Z881,Z881⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3878,(R (R (R Z5678 u100 100) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6056,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1182,Z2837,(R (R Z5029 u109 109) u112 112)⟩,⟨⟨(R u65 Z424 65),Z6368,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1556,Z3320,(R (R Z5325 u90 90) u124 124)⟩,⟨⟨Z705,(R Z6813 u40 40),Z705,Z705⟩,Z1788,Z3656,(R Z5501 u124 124)⟩,⟨⟨(R Z966 u84 84),(R Z7707 u40 40),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u62 Z2351 62),(R Z4355 u117 117),(R (R Z5734 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5826 u109 109) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u121 Z2542 121),(R (R Z4643 u109 109) u124 124)⟩,⟨⟨Z297,Z6176,Z297,Z297⟩,(R u121 Z1277 121),(R u121 Z2956 121),(R Z5213 u107 107)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z6468,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,Z1634,Z3425,(R (R Z5391 u90 90) u109 109)⟩,⟨⟨(R Z779 u12 12),(R Z7147 u40 40),(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R Z1923 u109 109) u117 117),Z3801,(R (R Z5568 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5898,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1123,(R Z2635 u52 52),(R Z4941 u90 90)⟩,⟨⟨(R u71 Z330 71),Z6248,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1388,(R u57 Z3022 57),(R Z5245 u124 124)⟩,⟨⟨Z609,(R Z6548 u28 28),Z609,Z609⟩,Z1658,Z3519,Z5426⟩,⟨⟨(R u65 Z843 65),(R Z7418 u40 40),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2010 71),Z3860,(R (R Z5625 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),(R (R Z2743 u54 54) u61 61),(R Z4982 u107 107)⟩,⟨⟨(R u71 Z366 71),Z6316,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1496,(R u126 Z3203 126),(R Z5299 u117 117)⟩,⟨⟨Z663,Z6652,Z663,Z663⟩,(R Z1734 u42 42),Z3609,(R (R Z5477 u107 107) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7529 u28 28) u52 52),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 (R u106 Z2119 106) 121),Z3882,(R (R Z5694 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6076,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u56 Z1197 56),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5034 u109 109) u124 124)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z6392 u47 47),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u63 Z1566 63),Z3335,(R (R Z5338 u90 90) u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z6866 u47 47),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1817 u107 107),Z3733,(R Z5517 u117 117)⟩,⟨⟨(R u20 Z976 20),(R (R Z7743 u28 28) u40 40),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u62 Z2364 62),(R Z4405 u117 117),(R (R Z5748 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5838 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1088,(R (R Z2581 u52 52) u54 54),(R (R Z4658 u112 112) u117 117)⟩,⟨⟨(R u7 Z308 7),Z6192,(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R Z1310 u28 28) u30 30),(R u121 Z2960 121),(R Z5218 u117 117)⟩,⟨⟨(R u76 Z584 76),(R Z6488 u52 52),(R u76 Z584 76),(R u76 Z584 76)⟩,Z1640,Z3443,(R (R Z5397 u90 90) u112 112)⟩,⟨⟨(R u76 Z790 76),Z7195,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1954,Z3823,(R Z5579 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5956,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1127,Z2648,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z334,Z6264,Z334,Z334⟩,Z1392,(R u57 Z3034 57),(R Z5266 u124 124)⟩,⟨⟨Z623,Z6572,Z623,Z623⟩,(R u1 Z1672 1),Z3530,(R Z5435 u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z7446 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2018 71),Z3864,(R Z5632 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6024 u52 52),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),(R u126 Z2818 126),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u71 Z370 71),(R Z6332 u40 40),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u126 Z1535 126),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z5308 u117 117) u124 124)⟩,⟨⟨Z680,(R (R Z6677 u40 40) u47 47),Z680,Z680⟩,(R u106 Z1755 106),Z3615,(R Z5483 u109 109)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7583 u40 40),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z2212 u44 44) u47 47),Z3886,(R (R (R Z5703 u100 100) u117 117) u124 124)⟩⟩,⟨⟨⟨Z267,Z6100,Z267,Z267⟩,(R Z1229 u84 84),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z5043 u117 117)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z6412 u28 28),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,Z1580,Z3373,(R Z5346 u90 90)⟩,⟨⟨(R u71 Z736 71),Z6925,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1876,Z3739,(R (R Z5530 u100 100) u124 124)⟩,⟨⟨Z1032,(R (R Z7751 u28 28) u47 47),Z1032,Z1032⟩,(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R (R Z4478 u100 100) u107 107),(R (R Z5796 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5807 u107 107) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1051,(R (R Z7768 u28 28) u52 52),Z1051,Z1051⟩,(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨Z288,Z6128,Z288,Z288⟩,(R (R Z1234 u84 84) u120 120),(R u57 Z2941 57),(R (R Z5199 u90 90) u107 107)⟩,⟨⟨Z519,(R Z6440 u47 47),Z519,Z519⟩,(R Z1604 u127 127),Z3384,(R (R Z5366 u90 90) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z7017 u40 40),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1894,Z3763,(R (R Z5555 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5848 u112 112) u117 117) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1103,(R Z2607 u122 122),Z4922⟩,⟨⟨(R u71 Z322 71),Z6212,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1353,(R u62 (R u57 Z2966 57) 62),Z5229⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z6512,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,Z1650,Z3470,(R (R Z5410 u90 90) u124 124)⟩,⟨⟨Z811,(R Z7275 u47 47),Z811,Z811⟩,(R Z1975 u110 110),Z3830,(R Z5601 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5976,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1137 7),(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z4962 u117 117)⟩,⟨⟨(R u7 Z340 7),(R Z6288 u52 52),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1459,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z5285 u109 109) u112 112)⟩,⟨⟨(R Z649 u109 109),(R Z6596 u52 52),(R Z649 u109 109),(R Z649 u109 109)⟩,(R u65 Z1701 65),Z3566,(R (R Z5450 u100 100) u117 117)⟩,⟨⟨(R u20 Z877 20),(R Z7471 u47 47),(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3875,(R (R Z5648 u117 117) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6044,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z1174 71),(R u63 (R u56 Z2830 56) 63),(R Z5008 u117 117)⟩,⟨⟨(R u65 Z418 65),Z6356,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1553,Z3317,(R (R Z5320 u90 90) u112 112)⟩,⟨⟨(R Z702 u110 110),(R Z6705 u47 47),(R Z702 u110 110),(R Z702 u110 110)⟩,Z1765,Z3632,(R (R Z5492 u112 112) u124 124)⟩,⟨⟨Z943,(R Z7615 u47 47),Z943,Z943⟩,(R (R Z2319 u47 47) u61 61),(R (R Z4282 u90 90) u109 109),(R (R Z5728 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5819 u109 109) u112 112) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z7846 u40 40) u47 47) u52 52),(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u57 Z2518 57),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z294,(R Z6160 u47 47),Z294,Z294⟩,(R u57 Z1248 57),(R (R u57 Z2948 57) u61 61),(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R u76 Z575 76),(R Z6456 u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3415,(R (R (R Z5386 u90 90) u107 107) u117 117)⟩,⟨⟨Z754,(R Z7104 u47 47),Z754,Z754⟩,(R Z1919 u109 109),Z3780,(R (R Z5562 u109 109) u117 117)⟩⟩,⟨⟨⟨Z35,Z5878,Z35,Z35⟩,Z1114,Z2613,(R Z4935 u124 124)⟩,⟨⟨(R u71 Z327 71),Z6236,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1373,(R u63 (R u57 Z3019 57) 63),(R Z5240 u112 112)⟩,⟨⟨Z599,Z6532,Z599,Z599⟩,Z1655,Z3501,(R Z5423 u109 109)⟩,⟨⟨(R u1 Z828 1),Z7404,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u7 Z1993 7),Z3854,(R Z5619 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5992 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1145 7),Z2735,(R Z4971 u109 109)⟩,⟨⟨(R u71 Z363 71),Z6304,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1472 u30 30) u61 61),(R u126 Z3197 126),(R Z5292 u112 112)⟩,⟨⟨Z653,Z6632,Z653,Z653⟩,Z1712,Z3589,(R Z5460 u117 117)⟩,⟨⟨Z882,(R Z7517 u40 40),Z882,Z882⟩,Z2083,Z3879,(R (R (R Z5683 u100 100) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6060,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u20 Z1187 20),(R u63 Z2839 63),(R Z5030 u109 109)⟩,⟨⟨(R u65 Z431 65),Z6376,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u63 Z1557 63),Z3321,(R (R Z5332 u90 90) u109 109)⟩,⟨⟨(R u7 Z707 7),(R Z6815 u47 47),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1803,Z3663,(R (R Z5504 u117 117) u124 124)⟩,⟨⟨(R Z968 u84 84),(R Z7713 u40 40),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u62 Z2356 62),(R Z4356 u117 117),(R (R Z5736 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5828 u109 109) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1077,(R u121 Z2547 121),(R (R Z4644 u109 109) u124 124)⟩,⟨⟨Z298,Z6180,Z298,Z298⟩,(R u121 Z1279 121),(R u121 Z2957 121),(R Z5214 u109 109)⟩,⟨⟨(R u76 Z580 76),Z6472,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1637,Z3427,(R (R Z5392 u90 90) u109 109)⟩,⟨⟨Z782,(R Z7153 u40 40),Z782,Z782⟩,Z1924,Z3803,(R (R Z5570 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5906,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1124,Z2645,(R (R Z4944 u90 90) u109 109)⟩,⟨⟨(R u71 Z331 71),Z6252,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1389,(R u63 (R u57 Z3029 57) 63),(R (R Z5256 u100 100) u124 124)⟩,⟨⟨Z615,(R (R Z6552 u28 28) u40 40),Z615,Z615⟩,Z1659,Z3521,(R Z5427 u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z7420 u47 47),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2012 71),Z3861,(R Z5626 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6008,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),(R (R Z2744 u54 54) u61 61),(R Z4983 u109 109)⟩,⟨⟨(R u71 Z367 71),Z6320,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1497,(R u126 Z3208 126),(R Z5301 u124 124)⟩,⟨⟨Z665,(R Z6656 u40 40),Z665,Z665⟩,(R u106 Z1743 106),Z3610,(R (R Z5479 u107 107) u124 124)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7547 u40 40),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u108 (R u106 Z2177 106) 108),Z3883,(R (R Z5696 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6080,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u56 (R u20 Z1200 20) 56),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z5036 u112 112)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z6400,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,(R u63 Z1568 63),Z3341,(R (R Z5343 u90 90) u107 107)⟩,⟨⟨(R u7 Z719 7),(R (R Z6875 u40 40) u47 47),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1822,Z3735,(R Z5519 u124 124)⟩,⟨⟨(R u20 Z982 20),(R (R Z7745 u28 28) u47 47),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u62 Z2368 62),(R Z4407 u117 117),(R (R Z5790 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5839 u112 112) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1098 u30 30) u54 54),(R (R Z2582 u52 52) u54 54),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u7 Z317 7),(R Z6196 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1311 u28 28) u30 30),(R u121 Z2961 121),(R Z5220 u124 124)⟩,⟨⟨(R u76 Z586 76),Z6492,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1641,Z3445,(R (R (R Z5399 u90 90) u112 112) u117 117)⟩,⟨⟨(R u76 Z795 76),(R Z7224 u47 47),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1963,Z3826,(R (R Z5582 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5960,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,Z2649,(R Z4954 u100 100)⟩,⟨⟨(R u7 Z335 7),Z6268,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1393,(R u121 Z3059 121),(R (R Z5277 u107 107) u109 109)⟩,⟨⟨Z625,Z6576,Z625,Z625⟩,(R u65 Z1689 65),Z3531,Z5437⟩,⟨⟨Z859,(R (R Z7451 u28 28) u52 52),Z859,Z859⟩,(R u71 Z2019 71),Z3866,(R (R Z5634 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6028,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2825,(R Z5004 u109 109)⟩,⟨⟨Z387,(R Z6337 u47 47),Z387,Z387⟩,(R u126 Z1536 126),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5314 u90 90)⟩,⟨⟨Z683,(R (R Z6680 u40 40) u47 47),Z683,Z683⟩,(R u106 Z1756 106),Z3616,(R (R Z5484 u109 109) u117 117)⟩,⟨⟨Z917,(R (R Z7592 u28 28) u40 40),Z917,Z917⟩,Z2304,(R Z4092 u109 109),(R (R Z5717 u107 107) u109 109)⟩⟩,⟨⟨⟨Z268,Z6104,Z268,Z268⟩,(R (R Z1230 u84 84) u120 120),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z5047 u117 117)⟩,⟨⟨(R u106 Z484 106),Z6416,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1585,Z3375,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨(R u71 Z739 71),Z6939,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1879,Z3756,(R Z5534 u109 109)⟩,⟨⟨Z1044,(R (R Z7752 u28 28) u52 52),Z1044,Z1044⟩,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R Z4482 u100 100) u109 109),(R (R (R Z5798 u107 107) u112 112) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5809 u107 107) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1054,(R Z7777 u40 40),Z1054,Z1054⟩,Z2507,(R Z4630 u109 109)⟩,⟨⟨Z289,Z6136,Z289,Z289⟩,Z1235,(R u57 Z2945 57),(R (R Z5200 u90 90) u109 109)⟩,⟨⟨(R u76 Z522 76),(R Z6444 u52 52),(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1605 u127 127),Z3385,(R (R Z5371 u90 90) u124 124)⟩,⟨⟨(R u71 Z748 71),(R (R Z7029 u40 40) u52 52),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1895,Z3775,(R (R Z5557 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5855 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R Z2608 u122 122),(R Z4929 u109 109)⟩,⟨⟨(R u71 Z324 71),(R Z6216 u40 40),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1358,(R u62 (R u57 Z2970 57) 62),(R Z5231 u117 117)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z6516 u40 40),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,Z1652,Z3471,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨⟨(R u1 Z814 1),(R (R Z7284 u40 40) u47 47),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1976 u110 110),Z3833,(R Z5604 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5980,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1139 7),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z4964 u124 124)⟩,⟨⟨(R u7 Z342 7),Z6292,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1461,(R u126 (R u121 Z3157 121) 126),(R Z5287 u109 109)⟩,⟨⟨(R Z650 u109 109),Z6600,(R Z650 u109 109),(R Z650 u109 109)⟩,(R u65 Z1703 65),Z3568,(R (R Z5452 u100 100) u124 124)⟩,⟨⟨(R u20 Z878 20),(R Z7472 u52 52),(R u20 Z878 20),(R u20 Z878 20)⟩,(R (R Z2078 u100 100) u112 112),Z3876,(R (R Z5661 u100 100) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6048,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u71 Z1175 71),(R u63 (R u56 Z2833 56) 63),(R Z5010 u124 124)⟩,⟨⟨(R u65 Z421 65),Z6360,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1554,Z3318,(R Z5321 u90 90)⟩,⟨⟨(R Z703 u110 110),(R Z6708 u47 47),(R Z703 u110 110),(R Z703 u110 110)⟩,Z1767,Z3644,(R Z5497 u124 124)⟩,⟨⟨Z958,(R (R Z7624 u40 40) u47 47),Z958,Z958⟩,(R Z2320 u61 61),(R Z4353 u117 117),(R (R Z5730 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5821 u109 109) u112 112) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u117 117),(R (R Z7848 u40 40) u52 52),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u121 Z2535 121),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z295,Z6168,Z295,Z295⟩,(R u121 Z1274 121),(R u121 Z2954 121),Z5208⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z6460,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3422,(R (R (R Z5388 u90 90) u107 107) u124 124)⟩,⟨⟨Z758,(R (R Z7132 u28 28) u40 40),Z758,Z758⟩,(R (R Z1921 u109 109) u117 117),Z3783,(R (R Z5564 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5890,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1118,Z2625,(R Z4937 u90 90)⟩,⟨⟨(R u71 Z328 71),Z6240,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1375,(R u57 Z3020 57),Z5241⟩,⟨⟨Z605,(R Z6536 u28 28),Z605,Z605⟩,Z1656,Z3503,(R Z5424 u112 112)⟩,⟨⟨(R u1 Z830 1),(R Z7406 u40 40),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u7 Z1996 7),Z3858,(R (R Z5621 u107 107) u117 117)⟩⟩,⟨⟨⟨Z88,Z5996,Z88,Z88⟩,(R u7 Z1146 7),(R (R Z2740 u54 54) u61 61),(R Z4972 u112 112)⟩,⟨⟨(R u71 Z364 71),Z6308,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1487,(R u126 Z3199 126),(R (R Z5294 u112 112) u117 117)⟩,⟨⟨Z654,(R Z6636 u40 40),Z654,Z654⟩,Z1713,Z3591,(R Z5462 u124 124)⟩,⟨⟨Z897,(R Z7520 u52 52),Z897,Z897⟩,(R u57 Z2095 57),Z3880,(R (R (R Z5685 u100 100) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6064 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u20 Z1193 20),(R u63 Z2842 63),(R Z5031 u109 109)⟩,⟨⟨Z436,Z6380,Z436,Z436⟩,(R u63 Z1560 63),Z3325,(R (R Z5333 u90 90) u112 112)⟩,⟨⟨(R u7 Z710 7),(R (R Z6843 u28 28) u40 40),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1813 u100 100) u107 107),Z3677,(R Z5513 u109 109)⟩,⟨⟨(R u20 Z971 20),(R (R Z7725 u40 40) u52 52),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u62 Z2358 62),(R Z4390 u109 109),(R Z5739 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5830 u109 109) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1079,(R u121 Z2548 121),(R Z4650 u112 112)⟩,⟨⟨(R u7 Z305 7),Z6184,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1280 121),(R u121 Z2958 121),(R Z5215 u112 112)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z6476 u40 40),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,Z1638,Z3428,(R (R (R Z5393 u90 90) u109 109) u117 117)⟩,⟨⟨(R Z783 u12 12),(R Z7155 u47 47),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z1945 u40 40) u54 54),Z3805,(R Z5573 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5910,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1125,Z2646,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R u71 Z332 71),(R Z6256 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1390,(R u63 (R u57 Z3030 57) 63),(R Z5260 u109 109)⟩,⟨⟨Z620,(R (R Z6560 u28 28) u47 47),Z620,Z620⟩,(R u1 Z1663 1),Z3522,(R Z5429 u124 124)⟩,⟨⟨(R u65 Z849 65),Z7427,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2013 71),Z3862,(R (R Z5628 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6012 u40 40),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),(R u126 Z2815 126),(R Z4984 u112 112)⟩,⟨⟨(R u71 Z368 71),Z6324,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1498,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5303 u117 117)⟩,⟨⟨Z667,(R Z6664 u47 47),Z667,Z667⟩,Z1744,Z3611,(R (R Z5481 u109 109) u112 112)⟩,⟨⟨(R Z913 u84 84),(R (R Z7559 u40 40) u52 52),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3884,(R (R Z5698 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6084 u40 40),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1210,(R (R Z2877 u117 117) u127 127),(R (R Z5038 u112 112) u117 117)⟩,⟨⟨(R u106 Z473 106),Z6404,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u63 Z1569 63),Z3351,(R (R Z5344 u90 90) u109 109)⟩,⟨⟨(R u7 Z722 7),(R (R Z6876 u40 40) u52 52),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1839 u40 40) u44 44) u52 52),Z3737,(R (R Z5524 u100 100) u109 109)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z7746 u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R Z4408 u117 117),(R (R (R Z5792 u107 107) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5841 u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1100 u30 30) u54 54),(R Z2585 u54 54),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u71 Z319 71),Z6200,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1312 u28 28),(R u121 Z2962 121),Z5222⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z6496 u28 28),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,Z1642,Z3446,(R (R (R Z5401 u90 90) u112 112) u124 124)⟩,⟨⟨(R u76 Z796 76),(R (R Z7254 u28 28) u47 47),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1969,Z3827,(R (R Z5591 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5964,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2658,(R Z4958 u109 109)⟩,⟨⟨(R u7 Z336 7),Z6272,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u76 Z1426 76),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z5278 u107 107) u112 112)⟩,⟨⟨Z631,Z6580,Z631,Z631⟩,(R u65 Z1692 65),Z3534,(R Z5439 u117 117)⟩,⟨⟨Z864,Z7454,Z864,Z864⟩,(R u71 Z2021 71),Z3868,(R (R Z5636 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6032,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),(R u56 Z2826 56),(R Z5005 u112 112)⟩,⟨⟨(R u1 Z389 1),(R Z6340 u47 47),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u126 Z1541 126),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z5315 u90 90) u100 100)⟩,⟨⟨Z689,(R (R Z6684 u40 40) u52 52),Z689,Z689⟩,Z1757,Z3617,(R (R Z5486 u109 109) u124 124)⟩,⟨⟨(R u20 Z919 20),(R (R Z7594 u28 28) u47 47),(R u20 Z919 20),(R u20 Z919 20)⟩,Z2313,Z4104,(R (R Z5723 u107 107) u124 124)⟩⟩,⟨⟨⟨Z269,Z6108,Z269,Z269⟩,(R (R Z1231 u84 84) u120 120),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z5049 u124 124)⟩,⟨⟨Z493,Z6424,Z493,Z493⟩,(R Z1601 u127 127),Z3376,(R (R Z5350 u90 90) u124 124)⟩,⟨⟨(R u71 Z740 71),Z6991,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1885,Z3759,(R Z5535 u112 112)⟩,⟨⟨Z1046,(R (R (R Z7760 u28 28) u40 40) u47 47),Z1046,Z1046⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z4490 u100 100),(R (R (R Z5800 u107 107) u112 112) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20957 ok20957)
