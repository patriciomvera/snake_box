import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s17976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138000521805862) (lf 90117) (lf 90117)) (lf 1417261) (lf 7315497005) (lf 100062001020968)) (node (node (lf 1155085) (lf 936856484028383244) (lf 1155085) (lf 1155085)) (lf 12685107373) (lf 3187075) (lf 8053801012)) (node (lf 819742003734659206) (lf 1630279) (lf 3309887) (lf 7114244168)) (node (lf 10805829783) (lf 6510321755) (lf 9060434006) (lf 138000521592844))) (node (node (node (lf 1597575) (lf 1130534359763107882) (lf 1597575) (lf 1597575)) (lf 4228243499) (lf 24696963180) (lf 7114326056)) (node (node (lf 647215) (lf 7305649331493499338784) (lf 647215) (lf 647215)) (lf 106115691405471) (lf 3195149) (lf 918834384642572342)) (node (lf 1515681) (lf 1663051) (lf 3359067) (lf 112158239883340)) (node (lf 2885984291) (lf 15504023779) (lf 819740897712701468) (lf 1130514567077117972))) (node (node (node (lf 10000343173) (lf 1130514569895690302) (lf 10000343173) (lf 10000343173)) (lf 12282388627) (lf 1859763) (lf 94565114118188)) (node (node (lf 9731940489) (lf 114361558663204) (lf 9731940489) (lf 9731940489)) (lf 106115557105825) (lf 3277079) (lf 100062672453686)) (node (lf 837755303000948874) (lf 130305886822541) (lf 3375481) (lf 126450951569498)) (node (lf 94569074278532) (lf 56631493189671) (lf 864776896805077020) (lf 1130493676758532122))) (node (node (node (lf 1630343) (lf 6125039683181291503624) (lf 1630343) (lf 1630343)) (lf 9076653869361651925142) (lf 2056379) (lf 100062001020980)) (node (node (lf 10403094675) (lf 15570960568) (lf 10403094675) (lf 10403094675)) (lf 13624729795) (lf 3195179) (lf 102262635315258)) (node (lf 846764701413228692) (lf 16040714443) (lf 3383707) (lf 1130494775062216712)) (node (lf 1035927981061849222) (lf 61030076604459) (lf 85769021243420) (lf 138001058627616)))) (node (node (node (node (lf 286739) (lf 1130512369261789222) (lf 286739) (lf 286739)) (lf 97318390292621) (lf 7449960551) (lf 112155286896680)) (node (node (lf 81000834017446539126980612) (lf 114361021661204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12684992669) (lf 3252619) (lf 8053932084)) (node (lf 1237141) (lf 56630687899719) (lf 3473729) (lf 8053801032)) (node (lf 12819095703) (lf 6510321693) (lf 9060565082) (lf 1130512367516958732))) (node (node (node (lf 1597587) (lf 138001998282822) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 974899) (lf 94565113954348)) (node (node (lf 1302673) (lf 7305676353091263610912) (lf 1302673) (lf 1302673)) (lf 105565935550622) (lf 3162383) (lf 100063611781174)) (node (lf 32437539397651) (lf 99740291233317385855918090) (lf 3391845) (lf 7114276950)) (node (lf 11476983971) (lf 15504007331) (lf 85769020932124) (lf 1130493676490096662))) (node (node (node (lf 11074117765) (lf 138002669535300) (lf 11074117765) (lf 11074117765)) (lf 1387172460461703204) (lf 958565) (lf 94564040491052)) (node (node (lf 11879456905) (lf 114361558679590) (lf 11879456905) (lf 11879456905)) (lf 7121298999747529801888) (lf 3244315) (lf 864793390150582330)) (node (lf 18143888236557) (lf 1062963875027648652) (lf 3473785) (lf 8053932128)) (node (lf 30239724216359) (lf 128108608643271) (lf 918820091662532636) (lf 138001058578458))) (node (node (node (lf 9740061023700435124228) (lf 114361558433800) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1531963) (lf 2056429) (lf 105559156588596)) (node (node (lf 1243008891726479364) (lf 127557309120586) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 15235375299) (lf 3440941) (lf 918839884214009920)) (node (lf 1302559) (lf 114912791199888) (lf 864791188308672523) (lf 1130507969201946632)) (node (lf 58827026571307) (lf 13355938164705535279146) (lf 85769960816668) (lf 1130514567882424352)))) (node (node (node (node (lf 1106053) (lf 138000521838634) (lf 1106053) (lf 1106053)) (lf 130303739076749) (lf 7449960551) (lf 112156226453544)) (node (node (lf 112711552966797) (lf 127557308678164) (lf 112711552966797) (lf 112711552966797)) (lf 4362592315) (lf 3482023) (lf 837769592691966006)) (node (lf 12416376969) (lf 113263053914246) (lf 3162439) (lf 112156629188684)) (node (lf 10625612834976808796176) (lf 794711) (lf 918820090991149084) (lf 1130485979774369812))) (node (node (node (lf 872488965) (lf 138004682637422) (lf 872488965) (lf 872488965)) (lf 105564995944592) (lf 13651122103079349665842) (lf 819749696221659180)) (node (node (lf 1302663) (lf 891813892027105312) (lf 1302663) (lf 1302663)) (lf 175926223028256) (lf 3293455) (lf 100061598629942)) (node (lf 85231410240267290920763402) (lf 112163810721930) (lf 3441003) (lf 8053850198)) (node (lf 29140078370853) (lf 13134604257418382180388) (lf 819740900531290140) (lf 138001058545686))) (node (node (node (lf 1105927) (lf 138004280164422) (lf 1105927) (lf 1105927)) (lf 1499191) (lf 8121147479) (lf 1035922479141044268)) (node (node (lf 14027202705) (lf 936857585553293354) (lf 14027202705) (lf 14027202705)) (lf 9445602264933327044768) (lf 3244321) (lf 918836585679126586)) (node (lf 18143888187405) (lf 7449731147) (lf 3219847) (lf 16846028917)) (node (lf 88859811084653856798556166) (lf 135805324288167) (lf 8486421093999130017820) (lf 1130514567479771162))) (node (node (node (lf 106507) (lf 7305604284502109274124) (lf 106507) (lf 106507)) (lf 1414164371814629402) (lf 1941693) (lf 112156629106740)) (node (lf 1220741) (lf 11953832472922519257092) (lf 3424565) (lf 105561170067520)) (node (lf 270367) (lf 1728707) (lf 100064887128118) (lf 138002669043720)) (node (lf 90068884478223274941366282) (lf 7315742821) (lf 918828887084204072) (lf 138000521789476)))) (node (node (node (node (lf 1597573) (lf 1130512369530224682) (lf 1597573) (lf 1597573)) (lf 8707709976289488486540) (lf 1958118) (lf 6443188264)) (node (node (lf 7527046286980976582794) (lf 936857584211116054) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 4228341815) (lf 3227913) (lf 864791190053584950)) (node (lf 1220745) (lf 1035941177349128326) (lf 3457353) (lf 112157300310092)) (node (lf 10805813393) (lf 1859683) (lf 7527046286976412385308) (lf 1130496974890811412))) (node (node (node (lf 1409392645) (lf 16846028984) (lf 1409392645) (lf 1409392645)) (lf 3959857203) (lf 2056419) (lf 7527109346167288709164)) (node (node (lf 1187857) (lf 936856485370560544) (lf 1187857) (lf 1187857)) (lf 106115691389089) (lf 3293461) (lf 1026920777310224438)) (node (lf 102814874558611) (lf 114912724082885) (lf 3457393) (lf 7114326106)) (node (lf 55528894341157) (lf 1062977070778040484) (lf 837755298638151708) (lf 1130514567211335702))) (node (node (node (lf 581639) (lf 138004682899566) (lf 581639) (lf 581639)) (lf 105015777091735) (lf 16577781943) (lf 94566053920812)) (node (node (lf 1812127763) (lf 114362766721098) (lf 1812127763) (lf 1812127763)) (lf 5033746499) (lf 3227943) (lf 102261024571450)) (node (lf 88521223397517) (lf 14027448523) (lf 3441021) (lf 1130485978969063432)) (node (lf 127005875298467) (lf 15638249700) (lf 85769021210652) (lf 1130493677161185312))) (node (node (node (lf 1155211) (lf 936839991353720844) (lf 1155211) (lf 1155211)) (lf 9224227824150620029082) (lf 909375) (lf 7114244148)) (node (lf 10256777031044682629126) (lf 13758931077) (lf 3359035) (lf 105561170198592)) (node (lf 4228112407) (lf 14094467220) (lf 102263910383674) (lf 1130488178260787212)) (node (lf 94569476931722) (lf 893005) (lf 6040223784) (lf 1130512369127571492))))) (node (node (node (node (node (lf 155653) (lf 138001058676774) (lf 155653) (lf 155653)) (lf 24741897609229) (lf 15906676941) (lf 102260621656104)) (node (node (lf 42334217805837) (lf 936857583540027404) (lf 42334217805837) (lf 42334217805837)) (lf 12685107357) (lf 3195139) (lf 7114326068)) (node (lf 10805764245) (lf 47833655337027) (lf 3375425) (lf 8053768264)) (node (lf 12819112095) (lf 6241869901) (lf 126450683002891) (lf 138001058463756))) (node (node (node (lf 1335435) (lf 16845832368) (lf 1335435) (lf 1335435)) (lf 7449468971) (lf 24696963180) (lf 918828887084269612)) (node (node (lf 81605370723245044590002182) (lf 936838893184253984) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 106115691372703) (lf 3244301) (lf 100061598515254)) (node (lf 1515657) (lf 58829979623499) (lf 3318163) (lf 1026932872340865100)) (node (lf 2886000675) (lf 15369789635) (lf 918820090991247388) (lf 1130534358286712852))) (node (node (node (lf 11074084997) (lf 138002669486142) (lf 11074084997) (lf 11074084997)) (lf 12550824099) (lf 1728691) (lf 918828888023990316)) (node (node (lf 10805715085) (lf 936857585150640164) (lf 10805715085) (lf 10805715085)) (lf 106115288670369) (lf 3293463) (lf 100063611977782)) (node (lf 837756402512576650) (lf 1062963875027697860) (lf 3408249) (lf 8053932122)) (node (lf 125355399856260) (lf 61029808136231) (lf 864776897476165660) (lf 1130494776270176282))) (node (node (node (lf 1122313) (lf 936836692550352904) (lf 1122313) (lf 1122313)) (lf 9076626847213796245654) (lf 893021) (lf 1026920777309929524)) (node (node (lf 10403111059) (lf 130857454469230) (lf 10403111059) (lf 10403111059)) (lf 14161600707) (lf 3244331) (lf 105559559307328)) (node (lf 846764701413228684) (lf 16040714439) (lf 3408255) (lf 1130496974085505032)) (node (lf 22542605918217) (lf 58830516477995) (lf 85769960767516) (lf 1130507970812559392)))) (node (node (node (node (lf 548883) (lf 1130514568285077542) (lf 548883) (lf 548883)) (lf 95119232770189) (lf 909419) (lf 6040387624)) (node (node (lf 95118293082253) (lf 114361558532116) (lf 95118293082253) (lf 95118293082253)) (lf 1564735) (lf 3285391) (lf 7527109351664846848054)) (node (lf 10805764233) (lf 98530627489893313900199942) (lf 3522881) (lf 125351439925320)) (node (lf 855771900802187414) (lf 6241755165) (lf 9329000538) (lf 1130514566540247052))) (node (node (node (lf 1597603) (lf 138002266718282) (lf 1597603) (lf 1597603)) (lf 106114751766673) (lf 811091) (lf 6863008545114027376684)) (node (node (lf 1695889) (lf 101166882226208) (lf 1695889) (lf 1695889)) (lf 105015844192414) (lf 3211535) (lf 918834385582129206)) (node (lf 50029725442067) (lf 99740291233317385788735498) (lf 3457381) (lf 8053801046)) (node (lf 8338730055520019054755) (lf 1876069) (lf 819740898920677404) (lf 1130494776001740822))) (node (node (node (lf 13221601413) (lf 1130534361507938372) (lf 13221601413) (lf 13221601413)) (lf 1387172460461703188) (lf 958517) (lf 94564443144236)) (node (node (lf 14026940553) (lf 936856485773213734) (lf 14026940553) (lf 14026940553)) (lf 9445602264933595545776) (lf 3277083) (lf 102260621770810)) (node (lf 51129505521691) (lf 1695823) (lf 3506553) (lf 137998776573974)) (node (lf 56628540153895) (lf 135805726957799) (lf 918820091930968092) (lf 1130507970409906202))) (node (node (node (lf 9740205138888510980100) (lf 936857583271591944) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 34638576050203) (lf 2056381) (lf 105559559241780)) (node (lf 1220755) (lf 1613893) (lf 3457325) (lf 105559559454784)) (node (lf 2214846491) (lf 14027440272) (lf 100064886849590) (lf 1130511267736879112)) (node (lf 58827831877675) (lf 13355929156955920744490) (lf 1026906484061798428) (lf 138002669240352)))) (node (node (node (node (lf 1138821) (lf 138001058709546) (lf 1138821) (lf 1138821)) (lf 6936768500368374268044) (lf 61030076833871) (lf 112156629106728)) (node (node (lf 6346382602072256233604) (lf 7305631311597431685142) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 35738356211759) (lf 3383707) (lf 8412553067204515938358)) (node (lf 1237129) (lf 1035941177349128326) (lf 3211591) (lf 112157300277324)) (node (lf 10625756950164884652048) (lf 745559) (lf 85768349745180) (lf 1130488178797658132))) (node (node (node (lf 1409359877) (lf 138001461477438) (lf 1409359877) (lf 1409359877)) (lf 12886352016) (lf 2056439) (lf 819749696624312364)) (node (node (lf 1695879) (lf 114361558630432) (lf 1695879) (lf 1695879)) (lf 21475368992) (lf 3178773) (lf 100062001283126)) (node (lf 85232590831888008332066826) (lf 113263322349706) (lf 3457387) (lf 8053932118)) (node (lf 55528357437477) (lf 128108474425541) (lf 8412535038512355262492) (lf 1130507970141470742))) (node (node (node (lf 73735) (lf 1130534361642156102) (lf 73735) (lf 73735)) (lf 34638307581975) (lf 8121147447) (lf 94565114265644)) (node (node (lf 1204243) (lf 13960151216) (lf 1204243) (lf 1204243)) (lf 9445602263833815416992) (lf 3277089) (lf 102260621885498)) (node (lf 51129505521685) (lf 647239) (lf 3375485) (lf 138004682154094)) (node (lf 88859811120682653817520134) (lf 128108608413863) (lf 918820093004709916) (lf 138002669191194))) (node (node (node (lf 221195) (lf 7305631306099873546252) (lf 221195) (lf 221195)) (lf 1414162721943142426) (lf 140754267504828) (lf 112157300195380)) (node (lf 10537312389) (lf 125907840311491) (lf 3473717) (lf 1026926274868412480)) (node (lf 2080595991) (lf 1728659) (lf 918836587893719098) (lf 1130534357481406472)) (node (lf 90068884532267570048622602) (lf 7315742797) (lf 94564040146984) (lf 138001058660388)))) (node (node (node (node (lf 1138823) (lf 1130514568553513002) (lf 1138823) (lf 1138823)) (lf 8707709974640019669132) (lf 1958094) (lf 126450683035688)) (node (node (lf 7527046286980775231620) (lf 127557308694550) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 4228341807) (lf 3260681) (lf 864791190456238134)) (node (lf 1515669) (lf 40136939708425) (lf 3195211) (lf 112158239834188)) (node (lf 12953329821) (lf 6913040483) (lf 774704903854850076) (lf 1130507970007253012))) (node (node (node (lf 2483134469) (lf 138004682702958) (lf 2483134469) (lf 2483134469)) (lf 3959873587) (lf 2056403) (lf 837764095804915756)) (node (node (lf 1140957193) (lf 1044943975939096608) (lf 1140957193) (lf 1140957193)) (lf 106115691323553) (lf 3162391) (lf 100062672404534)) (node (lf 6862900449933387776138) (lf 114912724082829) (lf 3482023) (lf 8053850202)) (node (lf 88255274378863047984037892) (lf 1062975421309026468) (lf 837755299040804892) (lf 138002669158422))) (node (node (node (lf 1122439) (lf 138004683096174) (lf 1122439) (lf 1122439)) (lf 101717107859607) (lf 206716307161204) (lf 864791188308672564)) (node (node (lf 3422773267) (lf 15570960560) (lf 3422773267) (lf 3422773267)) (lf 5570650179) (lf 3260711) (lf 1035930175722438714)) (node (lf 86322065875085) (lf 14027448519) (lf 3473789) (lf 1130488177992351752)) (node (lf 100066766635142) (lf 1908966) (lf 85768350154780) (lf 1130494776672829472))) (node (node (node (lf 1269899) (lf 101166882062348) (lf 1269899) (lf 1269899)) (lf 9224227824150619963546) (lf 210014640652350) (lf 6443188276)) (node (lf 10256777044239291965446) (lf 125907840311429) (lf 3391803) (lf 112156226453576)) (node (lf 253975) (lf 5839052823) (lf 105560230330379) (lf 1130491476795719692)) (node (lf 102266125508746) (lf 892973) (lf 6442876968) (lf 1130514568150859812))))) (node (node (node (node (node (lf 286725) (lf 1130507971215212582) (lf 286725) (lf 286725)) (lf 1351139264859242508) (lf 15906676909) (lf 102261695397928)) (node (node (lf 80999653353768227677749252) (lf 127557308612620) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12953559213) (lf 3219847) (lf 8053850164)) (node (lf 10134659209) (lf 56629748359235) (lf 3408193) (lf 125351037190216)) (node (lf 10671579287) (lf 6241869853) (lf 126453166162010) (lf 1130507969470382092))) (node (node (node (lf 1597579) (lf 138001461411902) (lf 1597579) (lf 1597579)) (lf 4228243495) (lf 3014764) (lf 94564040212524)) (node (node (lf 1187979) (lf 7305658338692754096160) (lf 1187979) (lf 1187979)) (lf 105565935583414) (lf 3260685) (lf 100062001168438)) (node (lf 828750302433935496) (lf 58829979607107) (lf 3490145) (lf 125351037190230)) (node (lf 11208532131) (lf 15369789603) (lf 85767947190300) (lf 1130488178931875862))) (node (node (node (lf 13221568645) (lf 138004280098878) (lf 13221568645) (lf 13221568645)) (lf 12550824083) (lf 1126035161941164210) (lf 918828888426643500)) (node (node (lf 11879456909) (lf 127557308809252) (lf 11879456909) (lf 11879456909)) (lf 141300197695665) (lf 3162395) (lf 1026920777712959542)) (node (lf 1286173) (lf 1062963875027697804) (lf 3424633) (lf 125351439925344)) (node (lf 1368103) (lf 13208400242012121219142) (lf 918820090991411228) (lf 1130496975293464602))) (node (node (node (lf 40134925950981) (lf 936839991085285384) (lf 40134925950981) (lf 40134925950981)) (lf 9076653868811560468630) (lf 208914994790492) (lf 102261695397940)) (node (node (lf 7748434236364146507923) (lf 936857586895470654) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15235342531) (lf 3260715) (lf 918839883140268096)) (node (lf 846763051944411276) (lf 1071971074416656582) (lf 837755301926486044) (lf 138000521560072)) (node (lf 162730472685604) (lf 13355938164705535475786) (lf 1026906483659112476) (lf 1130511269347491872)))) (node (node (node (node (lf 548899) (lf 138002669289510) (lf 548899) (lf 548899)) (lf 97318390243469) (lf 7449960527) (lf 7114129448)) (node (node (lf 112710479126669) (lf 1044942875622146068) (lf 112710479126669) (lf 112710479126669)) (lf 35738356244535) (lf 3318163) (lf 837769592020877366)) (node (lf 12416458903) (lf 98531217785703672605851654) (lf 3547567) (lf 126450951569480)) (node (lf 1318945) (lf 6510305367) (lf 819740897712603164) (lf 138002669076492))) (node (node (node (lf 7158066364012550996100) (lf 16846028976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105564995944592) (lf 811059) (lf 819749695013699628)) (node (node (lf 1302667) (lf 891809493980594208) (lf 1302667) (lf 1302667)) (lf 1581121) (lf 3244303) (lf 918834385984782390)) (node (lf 50031738724379) (lf 927853687049044106) (lf 3457383) (lf 125351037239382)) (node (lf 1351717) (lf 13134604257418382426180) (lf 7527091322972686172188) (lf 1130496975025029142))) (node (node (node (lf 11074183301) (lf 1130514570432561222) (lf 11074183301) (lf 11074183301)) (lf 11363716796102272647188) (lf 991351) (lf 94564443177004)) (node (node (lf 11879587985) (lf 936857585284857894) (lf 11879587985) (lf 11879587985)) (lf 9445602264933595545760) (lf 3178785) (lf 918836584605384762)) (node (lf 15944730714125) (lf 5302214727) (lf 3539321) (lf 16845766773)) (node (lf 30239724199971) (lf 131407277777063) (lf 918820092333621276) (lf 1130511268944838682))) (node (node (node (lf 79174032212100) (lf 936859782294880264) (lf 79174032212100) (lf 79174032212100)) (lf 32439015923739) (lf 2105581) (lf 105560230330420)) (node (lf 10537312403) (lf 42336097181763) (lf 3522861) (lf 1026926274868363328)) (node (lf 2214846487) (lf 14027423888) (lf 918834388870463542) (lf 1130512367248523272)) (node (lf 58827831894059) (lf 1941613) (lf 1035913683316555804) (lf 1130534359092019232)))) (node (node (node (node (lf 1204357) (lf 1130507971483648042) (lf 1204357) (lf 1204357)) (lf 8707709976289488486564) (lf 7449960495) (lf 112157300195368)) (node (node (lf 7526974222789667537028) (lf 114361021677590) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 4362592311) (lf 3178761) (lf 837769593363054646)) (node (lf 1515671) (lf 126457193447558) (lf 3227975) (lf 112156629221452)) (node (lf 10625756967207516225552) (lf 745551) (lf 85769020833820) (lf 1130491477332590612))) (node (node (node (lf 2483101701) (lf 138001998348358) (lf 2483101701) (lf 2483101701)) (lf 1466419) (lf 2023651) (lf 8412535047308448284716)) (node (node (lf 1695903) (lf 7305766425083811184672) (lf 1695903) (lf 1695903)) (lf 106115691421873) (lf 3195157) (lf 100062672371766)) (node (lf 85232590957989897477251082) (lf 1679437) (lf 3285391) (lf 125351037239386)) (node (lf 55528894308389) (lf 128108474179749) (lf 819740901202378780) (lf 1130511268676403222))) (node (node (node (lf 188423) (lf 138002669584458) (lf 188423) (lf 188423)) (lf 11437512784544503578662) (lf 974951) (lf 94566053789740)) (node (node (lf 1543675923) (lf 114362364067908) (lf 1543675923) (lf 1543675923)) (lf 1597507) (lf 3309861) (lf 102261024538682)) (node (lf 51129505521677) (lf 7449731143) (lf 3391869) (lf 1130480481410842632)) (node (lf 88859811120685952419553286) (lf 131407143297191) (lf 918820093944234012) (lf 138004279803930))) (node (node (node (lf 352267) (lf 936836692818788364) (lf 352267) (lf 352267)) (lf 105015911211163) (lf 974959) (lf 6040502324)) (node (lf 1237015) (lf 15369543875) (lf 3522869) (lf 105560230592576)) (node (lf 4228112411) (lf 1728709) (lf 102263910252602) (lf 1130484879725854732)) (node (lf 90068884532267569981440010) (lf 7315742765) (lf 94564442800168) (lf 1130507971080994852)))) (node (node (node (node (lf 1204359) (lf 138002669322282) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 16040902862) (lf 7114276904)) (node (node (lf 385035) (lf 7305631313796454940698) (lf 385035) (lf 385035)) (lf 96111964126363120197550110) (lf 3293449) (lf 8412580088802280210486)) (node (lf 12416458889) (lf 180324806475844) (lf 3260747) (lf 1026932871938179148)) (node (lf 1335331) (lf 7181475939) (lf 774704904257503260) (lf 1130511268542185492))) (node (node (node (lf 4630618117) (lf 1130511271360757822) (lf 4630618117) (lf 4630618117)) (lf 12550856883) (lf 2056371) (lf 864785692898099244)) (node (node (lf 2214731789) (lf 127557308776480) (lf 2214731789) (lf 2214731789)) (lf 141300197744817) (lf 3211543) (lf 100063611928630)) (node (lf 711654513434574986) (lf 112713566560397) (lf 3359091) (lf 125351439925338)) (node (lf 125905692565667) (lf 1062977070777794724) (lf 837755299711893532) (lf 1130534358420930582))) (node (node (node (lf 1237127) (lf 936825697433911304) (lf 1237127) (lf 1237127)) (lf 105015642742935) (lf 206716307161204) (lf 100060390408244)) (node (node (lf 5570256915) (lf 114362364133444) (lf 5570256915) (lf 5570256915)) (lf 6644392003) (lf 3309863) (lf 102261695660090)) (node (lf 88521223348365) (lf 16040730831) (lf 3539325) (lf 1130491476527284232)) (node (lf 126455045701766) (lf 1908964) (lf 1026906483659063324) (lf 1130496975696117792))) (node (node (node (lf 1400971) (lf 1071953477733564428) (lf 1400971) (lf 1400971)) (lf 9224218816401005428890) (lf 2105536) (lf 125351037190196)) (node (lf 84023517546408279781031942) (lf 15369543813) (lf 3244351) (lf 112157300195400)) (node (lf 516127) (lf 6107521051) (lf 105562445267008) (lf 1130494775330652172)) (node (lf 837764100167843978) (lf 7315693645) (lf 918834384642424872) (lf 1130534359360454692))))) (node (node (node (node (node (lf 286731) (lf 1130511269750145062) (lf 286731) (lf 286731)) (lf 97318390292645) (lf 15906480301) (lf 105560230330408)) (node (node (lf 81000833945388945089052676) (lf 882802293920530452) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12953559197) (lf 3227907) (lf 125351439925300)) (node (lf 12416376981) (lf 47834058006599) (lf 3440961) (lf 7114276936)) (node (lf 12819095707) (lf 6510321741) (lf 7114276871) (lf 1130511268005314572))) (node (node (node (lf 1335443) (lf 138001864065092) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 974947) (lf 94564442865708)) (node (node (lf 1187975) (lf 936839992695898144) (lf 1187975) (lf 1187975)) (lf 105565935583390) (lf 3293453) (lf 100062672257078)) (node (lf 1269787) (lf 99739700883462732043010058) (lf 3514795) (lf 126450683035734)) (node (lf 11476967587) (lf 15504007363) (lf 85768349843484) (lf 1130491477466808342))) (node (node (node (lf 10000375941) (lf 1130534361105285182) (lf 10000375941) (lf 10000375941)) (lf 29140480991253) (lf 991349) (lf 918828889097732140)) (node (node (lf 14026940557) (lf 114361021808678) (lf 14026940557) (lf 14026940557)) (lf 141300197630113) (lf 3195163) (lf 864793389076840506)) (node (lf 18143888236565) (lf 1062962225558880396) (lf 3449251) (lf 126451891093600)) (node (lf 30239321546787) (lf 131407277777123) (lf 85767947354140) (lf 138000521707546))) (node (node (node (lf 40134926016521) (lf 114361021562888) (lf 40134926016521) (lf 40134926016521)) (lf 12953526455) (lf 2105595) (lf 105558888153140)) (node (node (lf 1220629) (lf 127557309071428) (lf 1220629) (lf 1220629)) (lf 14161633475) (lf 3309867) (lf 918839883542921280)) (node (lf 846764701413179532) (lf 14027440332) (lf 85771235835932) (lf 138001058430984)) (node (lf 1400875) (lf 13355938164705535475754) (lf 85769021292572) (lf 1130512368859136032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130534359494672422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130304007577741) (lf 909415) (lf 8053653544)) (node (node (lf 112710479093893) (lf 936857584076898324) (lf 112710479093893) (lf 112710479093893)) (lf 35738356244511) (lf 3449251) (lf 837769592289312822)) (node (lf 1319063) (lf 98531217821735768159698950) (lf 3178821) (lf 112156226535500)) (node (lf 53330676293661) (lf 794715) (lf 85766739132444) (lf 1130534357749841932))) (node (node (node (lf 1089541) (lf 16846225584) (lf 1089541) (lf 1089541)) (lf 11879678096) (lf 679987) (lf 819749695953223724)) (node (node (lf 1695883) (lf 114361021759520) (lf 1695883) (lf 1695883)) (lf 21475369022) (lf 3260687) (lf 918834386655871030)) (node (lf 50031738707987) (lf 113263389532298) (lf 3391851) (lf 7114326102)) (node (lf 29139809902627) (lf 13134604257418382426148) (lf 819740900128636956) (lf 138000521674774))) (node (node (node (lf 13221666949) (lf 138002669551686) (lf 13221666949) (lf 13221666949)) (lf 1387172460461588500) (lf 8121147495) (lf 1026915279752085548)) (node (node (lf 14027071633) (lf 127557308825638) (lf 14027071633) (lf 14027071633)) (lf 9445602264933595480224) (lf 3211553) (lf 918836585008037946)) (node (lf 51129237069837) (lf 647243) (lf 3187075) (lf 138001460928574)) (node (lf 88858040197222780681601030) (lf 135805324288199) (lf 8412634117704157593628) (lf 1130512368456482842))) (node (node (node (lf 1138699) (lf 127557308579848) (lf 1138699) (lf 1138699)) (lf 1414164371814629418) (lf 2105533) (lf 112156226453556)) (node (lf 1286293) (lf 55530505183301) (lf 3391797) (lf 105560230543424)) (node (lf 4228128799) (lf 1728595) (lf 100064886997046) (lf 1130514566271811592)) (node (lf 90067113590792198824411146) (lf 893035) (lf 94562832187432) (lf 1130494776941264932)))) (node (node (node (node (lf 1335429) (lf 1130511270018580522) (lf 1335429) (lf 1335429)) (lf 8707655931444491223180) (lf 7449927759) (lf 7114244136)) (node (node (lf 7527046280383705464964) (lf 114361558548502) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4362592303) (lf 3211529) (lf 7527136373262611120182)) (node (lf 12416360585) (lf 126457663250566) (lf 3260743) (lf 1035940071327088716)) (node (lf 12953329823) (lf 193520556802080) (lf 6715389547731715719196) (lf 1130494775867523092))) (node (node (node (lf 4630585349) (lf 138002266783818) (lf 4630585349) (lf 4630585349)) (lf 3691421747) (lf 2023635) (lf 819749697295401004)) (node (node (lf 927828394321723526) (lf 7305793446681575456800) (lf 927828394321723526) (lf 927828394321723526)) (lf 106115691389105) (lf 3227925) (lf 100062001315894)) (node (lf 85232590957989897410068490) (lf 12249124504285601153092) (lf 3408241) (lf 126450683084890)) (node (lf 29140078338053) (lf 1062977070778040516) (lf 7527109337371195686940) (lf 1130512368188047382))) (node (node (node (lf 319495) (lf 1130534361910591562) (lf 319495) (lf 319495)) (lf 105015777091751) (lf 974903) (lf 94565114314796)) (node (node (lf 1812111379) (lf 114362498285638) (lf 1812111379) (lf 1812111379)) (lf 4765294659) (lf 3162407) (lf 102261695627322)) (node (lf 51129237020685) (lf 909391) (lf 3416479) (lf 1130484879457419272)) (node (lf 88859811120685952352403462) (lf 9076870067985174806694) (lf 85767947468828) (lf 1130534358689366042))) (node (node (node (lf 614411) (lf 936838891842076684) (lf 614411) (lf 614411)) (lf 9224227824150620029098) (lf 974911) (lf 6443155508)) (node (lf 10256632915856606773254) (lf 15369609413) (lf 3359031) (lf 1026926275271098432)) (node (lf 253979) (lf 1613973) (lf 102261695397899) (lf 1130485979237498892)) (node (lf 102815948431523) (lf 893029) (lf 112155286732840) (lf 1130511269615927332)))) (node (node (node (node (lf 1335431) (lf 138004279935018) (lf 1335431) (lf 1335431)) (lf 3154468903) (lf 16040902862) (lf 8053801000)) (node (node (lf 385055) (lf 936857584479551514) (lf 385055) (lf 385055)) (lf 106115691405495) (lf 3178765) (lf 864791191127326774)) (node (lf 1319049) (lf 180324806459400) (lf 3391821) (lf 112157300359244)) (node (lf 2617548835) (lf 7181492323) (lf 774704904928591900) (lf 1130512368053829652))) (node (node (node (lf 9463472261) (lf 1130512370872401982) (lf 9463472261) (lf 9463472261)) (lf 12282388643) (lf 1859795) (lf 864785693569187884)) (node (node (lf 2214731785) (lf 114361021792292) (lf 2214731785) (lf 2214731785)) (lf 106115557171377) (lf 3227927) (lf 1026920777310273590)) (node (lf 837756402579759242) (lf 114912724033677) (lf 3252619) (lf 125352379449434)) (node (lf 125905692565637) (lf 1892455) (lf 864776896402423836) (lf 1130491477735243802))) (node (node (node (lf 1368199) (lf 936830095480487944) (lf 1368199) (lf 1368199)) (lf 9076653869361651925158) (lf 206716307161204) (lf 100061598367796)) (node (node (lf 10134659219) (lf 114362498351174) (lf 10134659219) (lf 10134659219)) (lf 13624713411) (lf 3457321) (lf 1035930175990972474)) (node (lf 720662262378037388) (lf 13893198023) (lf 3359103) (lf 1130493675550572552)) (node (lf 126456052375686) (lf 59930564976683) (lf 1035913683048022044) (lf 138000521756704))) (node (node (node (lf 1663115) (lf 114361558466572) (lf 1663115) (lf 1663115)) (lf 12953559227) (lf 3162371) (lf 7114276916)) (node (lf 12282159251) (lf 1026932878448541828) (lf 3277119) (lf 125351037157448)) (node (lf 10805829787) (lf 12765561280206010400794) (lf 9060483144) (lf 1130496974353940492)) (node (lf 102266058326154) (lf 7315693613) (lf 100061598367784) (lf 1130496976098770982))))))
set_option maxRecDepth 524288 in
private def p17976 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124e13882af092613e24ddc23904910d464208351108d26e603d846103f526de0c382aa936b0b0c0ac878104061fc24d9c17f02b1249e0c28926935f01ec23089ae936301ec230803100661e143cd89af81c2056c0a0423b84760a64138415d818605724d6c35d083525963e283e10fa123ee47d875a922f015440c896502f6245a4ccc353069e26624d5c4610312096415549a981c224f2490c0a9015a24823bac9a913561dd40a38778935705440a4879293531e543df814d0ef505ce2308172934f02d420d41738556099c153416b82e61e940b587a6934b102c24049a381ee036406a8792882f015c25784db0146105c0eb49a190360b8440c499f865e0cec19a8031010d267607b87ac933714fc24c49738ede0b843b6406f88c201bc03980750f861ffc0c389729333202c1708808932f0154051895d01f9265606980d9127a1f0a19dc07f05c20cbc3c4833b109d264e08e876282e705b40b987be9323118421e843303060ae413182aa931f202c1e1884c931b1544250498b8f861f441e182e10f9d23ce218846511e614f24c4c0490125256e4ad84d8930f05ac0a480a3010e12a42a7849e930b118420586de930711ac0858105820a05824c0c46b007e01040b2493186b224c24bfc35106aa2132244c48912fb12b4051497b80ae0164404497983460742498c079126125de16c897586f60c3a4b9c90b12e3009c0ff496f82b21f7a4b6c35106aa25ae41582e1105125a61f082d906fa0caa493c07b124d259e25f80f692cb034c06c893d0f892506034800301ed010e02188fe8997132c4a0882292c70d6405b494192a624d402f846b08c2095c15c82ab03b602b405a8187005606940b183330fbe1f1c3c087f1102220ac0a4837d0406166a265c05f099606944a0496192ba028a4afc53f097d257625f895b8a7e12b24acc07300ea1f120aec07902ba24824aac54f0975132e265805f1283076c12b8822925b01544a0491786f603f2489c05f04ae076a265c46b08d201e441d82150902005c0158913015202d40b4809701260ccc19a81451022009c49e8075122e1f1c41580d906ae0df41f08329099604ca489c46b08d201e441d821508ce118415382ab04ae244c169819b0125245e23089170556095c12e87b0922f06243d7491388d6119c23080a90186244a3fbc7f70ebe0c6c3fc483b88c22552240c46b08d2118448b848100f224b447c883b042a25560d481fe907723e449b883a929b0efc1874949855a064249bc461056e095c15248f9925a1ff4240894d101e23e40f1877300b624be01f806c91f324bc407883111f2245c24082091042087c03a805708c2247c05184ad091213644948251126d23e6240883105761fb405f877310b200fc47c4937926e0a92245c4db0916130407b492d8902245c106883089af0ab412882a482b305644a344858a9e135a240c481015a2562240c78f122e254c15d87ed017a01c44aa8821129225640588189030e1ef43eb814901b2015448f892d127e028c10f880f03b6094407b84bb097a120424284cd098e064c1c7813292b3245c4a9846112b1252648b895308c225244acc937054d25263c7891712a60aec3f68027127a1f5c0a48955104211ac234821b034a203c10f8057005602f44968071016a062419987bd10ae247c06c837d129125563c7891712a60aec3f680bd125a01c41008461040e07fc3fe8027005600ec49e87d70292021424f8481098a255415380b503120ccc3de885701b2255e1be813292ab245c49b895388d611a44a8c461043208744a7c07d129d253648b846b08d2118405280a9054e08ac4a68219043a253e0d381fe929b031c42c494b867621624a4c1330146131c28ec55109550aee0c1846105760a9a265c4cb0a6a147249fc0d900aa24fa492c461054e02dc156834b0322028c49284cc928f11844a2c07b027d248e491814900f21e3a4a1c43d0866017402f826312350ae6230818305720a9a4a0c0d9014624fe25484ab095a12042428489099a131c25f819302660e3407c493d830e242a49dc0f700d212ec2a784949273154425a4937856e20ea49ac461126701f40fd493186760cba2b1c5630a5f155c297448d89ba028c24684b0924f1184493492f925a1fb40b48461054e0aec418492d82d211840b5816d0fae1ef4495c07b124d24a60d181ce924f038c0a149258a9e12a2491c145028e05243d1878f1243011c049491f86a60d3c48ec85305c2215a48dc46101620aaa48cc46101520aaa29cc1a503b512462488538922f20c4117891581a22162489c2d3054d24462348439008601141dd48ed889a11ec476845a921f0064486c02b0381154e2a9846492171184484c07b0285241e2a185038aae13ba247c545091e141c15744938926140a27bc56109ed24060cc80ef02c113c61258465120213c2290c5610a410db62a384f086cf100c17b834286bf0d9c055836c85c301fc1af82e1066509f6230828104f92416230827c9207018418843c987920f3c22249018a8e156247fc05b00d923f606682c3046523ee1be876e865b01fc16f832c91f3016c065806c865b0ce41ac832c91ef0d6c18848f5851211ca479c5610aa523c6223845d075e23be2a185298aae14a2476c5410abf15842af445f888e114c22f437386e20dcc01648eb87f6109222dc44708b5) (ReplayFast.packedGroup 6 0x26c43f180bf00d2125424c854f0a7e12ec26880f701f6034c1c88948936b1184148868e9367134c2608169015a014c23080f701f6034c1c68949828205140c946f9815208cc0bf81e3129e02d415686f9129226cc20d84790ff926ce0fe80b5083625d623c882092a71f740fe87d8929f02a405f80bb0fb2276c3bd4949813a049c0b7817f02d202d402984130a6a130426989cb039705a4056805308c2072a37cc09d024e05bc0bf818702d202d4056805308c21f8c3fa80bf03fa205420985350982134c0e5c0f70322034c37c409d824e05bc0bf818702d202d40568053127a094c04e87e303c607240e580bf104a1fd40fe881500ea106c423835707c2028c42084ad05c20ccc29f883f05aa14544ba493d924e061c4ea87b292270ab4411c20104591fc628387768e670d3c1a987b905c21eda04ec17f030e02b4029846104a626c43f180bf00d2125424b854f0aa212a425d84a10d92027410f8825102a26e428381ff04021e1401380850df305140a046c9830e05fc3f180bf02d2014c364879b01aa03e41bd883f05c2210403b86e1869e028a364c18702fe1f8c05f8169016a02b40298461135e03843c2814100e20514051834f06a6267c4204689904a094c3d7441d82d202a4235846904361f644a4822c8827087c0d18075095e136c05181d7077e104c20e4259817202fc05d87bf0ef20b0c12c466d88c226da28ec00f0146147424144e78a46139a332c4610fe2253c40844b1834612c414e826b0cb311e420d87d6896313f4280853f0a46136425881d70c2f028c1df8357083b107448f457b8af61f5a0fec1a703f915ee13588208aef0ccc4154547818a141c3ff8221100a151615b82328a0f01e4230820903f513ee25580a289df02fc05d87db13661df226fc0d701aa1f0c49387aa892701f441d4395828a05244c4878283fb118403e820703f9091e0d2891283cb036407b41af88c2061c153419980ea07ba0b7c1030476185c0b78199048e06bc493843d08660a5c2a4853b09be0e540c381e504c90e56081823b00c6066412389a9124e10f4219839502e609921cac1990c2e08ec081816f048e06bc14b85490a76137c0f2c1c503c9091e493807b08d610f4219846902fe05644a9824704c10a5e2238732833305bc081823b00c60a5c0cc89a904ce1fc409fc07b08d6118411680a9018a04fc48580e102cd0666081816f052e01ec230817f027e066c0cc822d0fe10a5e081823b009a0704493843d0866009c0d2893d04c9013603d846b08c2005402680490282050c0bf8166848f099441d88fd043105be1ca8447020608ec03184610e6615142a38507048e05bc4d482670cca19b414882ae848f185c1ca84470e6615142a38507035a040c493807b047606340bf82471216056401382971372124c0d882b30cda26d416188108927040c03d81ad02fe05644858027052e118411d8927048e18a431d849304ce18fa1cac617035a040c03d81af02fe242c0ac80270cf206c432c829788d611a423081ff0435091e21e843304c20aec41141af8d1208ec08180631352099c23086f909261b820b7c617036206b411d810300c626a4133844b124e01ec235843d086611a4230873302de151411c82470a8e1b2431d8507055e0a2c132883b13ce086c4d7879882df185c225823b0206018c4d487330a8a151c28385430aae13ec27781b1035e06b41338053124e01ec128843d0866118412589cd017e15ec157828b02de0a5c14889bf04ca1b742bb89e7072a028c256853f097e20ec3d680d51339279e234846b13cd15ee230857b0dde1b241398271044207c40b784e10aa212ac1ca80a2939b040c493823b04a211843d382b301aa15ec364827304e205ec11089cc93cf079c10a89e38436031411949a9924e10f42198125135209824e5c4791347106c3f645a98aae13ea27cc053017e05b40c880f712be13420b5c0a90465040e3e384f9137a13e411d843d0866272c27c816b02061e4a27cc23301a21f4a272c7c104b7031412cc20d045905ae11d87c904ce05ac3e380cd046505ae3e4823b0f7e096c0b7816b04b21f2a12dc7c708d6039c0b087c90476099c2d4877513121f04062807904a2278c3e584f904b61e9441d822d00aa268c3e289590402130411081a10a6a139227cc23b0f92099c30b87c309f2078c4f2c1110eb5278e3e3846b01ce05843e4823b04ce16a43ba89890f820314128825704b21f0c3d2822d00ae067c4d18201041213043e289590a6a087c272c4e503e116a623085a90b8616f4249c2390522124a4c4c079018a08344c449e185761f1a4efc9c90a0d275649389d493bb11e43de49db841a08ba22ec45d13b311942a185570aa9275e17b83ba820f005401f81670281040e2358467020e040c16649d5816a11e44e9c41b0f79273e27a850d0a9a1cca11dc23b08c2273c36e49d188c20adc15249cf87261b5a11dc23b139e1aea399c44d08b908ee11d87328cf319fc1c986788477115c223845d0a86155c27d823a8e671d0c1c98732939f0e4c35a49cd83e203dc4af84e29397099c13049c98a8e15124a9c2bb12a5271e49387c88c2f18741c98616938b112c11c824a93870ccc42049c183fe20524dfc4610c760a4431f44f98f861f2c21e843308c21e94132825309f21a524dec2b70f9113e614c82910d3d)) (q (ReplayFast.packedGroup 6 0x36403587f3006a067c1ea84950a9e11fc25d800f01f20b541bd8311106901ae00387c900e602fc0b480b5015a014c0fe83951026064449f821f09a6028c29a834f06a612944cf8836800b001c03587c70f920adc002406b82d202fc029807301b2079427c84bb098205140a4854f0a6a001424a84af09b60f5403582b705250f5602981e3006a01a2149c78313121fca026c461055a013412882a503d1096e0568461033a068c4e041e9831a03d4003818a83270cfc04a404d855a02fc00381690152014c02680050f8601cc0f284bb0982153c29a849f095e266405181e90fde00d44008803045a151c10081930ef907a600387c300e60ab405f80a910022624116877d0402074e0188192800b001c054800504661f1a002c169000a02fc029807303ca12ec260854f0a6a125425784db02d61e04035803103c601a20e5c3bf083d064e0a4808481f720840fe87fc800b02fc0b480a900a603ec03981e5097613042a78535092a12bc26d800503c608cc035c169016a19940d1821f0146075c4b683bf083e20c2026c2ad031a001c2358163009a03ec039846b031a001c0b1805302d203ec0f284bf0a7e132406c814512ae01aa002c0bf02d202d4029848b00d2087c1138005006a19940e98507077e107c41040fb817e001c0b480fb0916087c3e385070f8903ee00381e3039501ae003816900a601ac29a84c103ca03ec3e882e106f61f3a035c18d017e126c0c9806a839713943e3419388d606340038163016a02b401b8193065e24c419e8848832700d40e5406b88d6001c0b1816100a6018c034806b03c6064c0e5c7fb04b620aa0c9c047016a02b4170832f06660cf43fb809112190136235818d000e058c0a2816900a61f0c03980d903ca12fc29f84c902660df440589311019001e0b480b5015a10f42198461124e061c0bf8007127a0a4c026826509de20143ed8845103e1ffc4dc81ff0402009c0158141066605144058077032626d440089b30a0e14d43be84a50109064e42284ef032213e426984df0a6a1e5c25289af010a1df2026c0b50926064c37c804c832701d403880770efe206c498881c809b124c149893d02fe061c0b48053009a20543ee80bf0396028c25681930a7e000c4b341cb892602d4114841b1041064e49e817f09261f7405f829302d202a4056805308c212a4256854f0a7e127c26684bf01ee072c06982ad028220440a2822d083a0804042404d83260a4c49e818702d2014c0268003136203dc1108960809b064c149893d030e05a405a80b1015a014c230804d0282009c01480d3066603dc2608535095e145c0518221044607744208847077e0f544bb883e832702ec0f4404d82fe01342098187009a12840a28293127a05fc0b48053014612a4256854f0a7e133425f80fb03261f7a250c221104901360a2818702d202d4029804d03d2107405182210446106c423441d852624f40bf816900a612a4256854f0a7e133425f80f701f6035420e81938722064a20ec77b135e1e520f4c12702de05fc05a80bf0fd61dec49889290fd101360a28493024e05bc0bf816900a6020405d84a1040207a410180a30952153c266841d034a01340e044a181760a4c49e818702d202d40588053010a128c250853f0aa212fc25580fb01460dec1108223107e211c1ea83168d930f5420f4293800e05fc0c38169016a02b402984610d9213bc40287db1332211440f87ff137207fc1008027005605041998145101601dc1498551094202143be850710010a4e25584cf01460a4c0c8481f800e26640c3880509de049c0b78169016a014c03a8221014612b429f8515103e202c1f088518836203a422c03100661df44d78796903f001c4cc893d016a02b402982e10666202416a82df06f60c2c18d88068d9302d436486f986ae106c48f46c9892624f40c386f90a22145428b854f0a7e14d424f84ad0982207c40a86c90446211c04e8844903f1be428a853f095a124c0bf816900a624ec3ee80bf10a2207c03b809d01462506114882092771be428a853f095a049c0b7817f02d202d402980750442028c05f885112530f844d147f9816a02b402980630ff60b8419987f905aa0b7c1bd87f706151be637c885083c302d405880ad10820b84199883f00560b541bd894d03c12146249825102fe061c0b480b5016202b4029846103b6009c0158141066605143f48841103602fc03a8221014612a42a784cd052a064237cc49304a224f4093816f0162014c37c83e103be207c1df83d312ee206237cc251127a02c402981df077e25dc37c885307a6216a37cc3d5013a214230bc31b061917fe1df81dc893b0ab4119409d816a0f3420f4007927a05fc003809d082702fc3ef409d800e02744938187087a10cc0e28265024e05bc0bf8169016a014c24e81e3104a1f7c33284130a6a130426989b3136a072a24ec09d02d22524112848b80a6127429184dd039e0024002893a800f122c003449d80a61274261894089171be44a48225013a05fc0b48053017e02ec3bd89af0a0e1e543ee80d5091624a2003c6f91292089404e8169016a014c2ff8535095e136c0e781d5000e185a4dbc357123d17fe37c8949013a17fc4d989b692b7256c0ea49b782fe02d44e545ff8df202744938187087a10cc0e282650bfd252604e818702fe05a4056805308c2) (ReplayFast.packedGroup 6 0x69418c41f58002124c4d38975134e07d418980070002124c4ac835302d2014c11480a309561544270826b067607bc10082d68677269c0fa831304d6001c000849312b20d4c0b480530452028c257853509fe027405480b1033a124c114831983b6094424e829c85af0274054822e83bf014c05184af0a6a13fc256853f0a2a12ac2a884e106360b5c18683bf03ba077c0ce825103de244c14e43138002124c00382f182de0a964b287d684b30f841954229844225020fac353134e001c000849312b205a405a80b1015a014c1978333067207d441088170452078405141f586a6269c0038001092625640b480b100a6088405181e108f2212a0f0c4ad0a7e145416a802b00a60c6c2ff830c83ab09440ed41cb926e1ec204ec00103962094265809d105d074e20088f2839f0884135800b001a04dc19281f4839720bc000809d032b11e4418400382d2000c05184ad0a7e145442081e105c2094441f837b132d064e0008493102a001c4ac80b5015a014c01a81a1001e07c416a83e11385052e4bf8853069a215a037c4a9014501964988840800302d420d800080070d3c1a9884105c220fa000c0010312000c002c005044e08a44024005901e0894423400380de00040c08189000e05a4056805308c2001440787d70fda211c48f8073014612a42a78495000620840ff81a707aa1ff2001c0070fae01cc0b48053123e028c255855109c2131c05a80a9015a09ac0d181ef0402248c098813500060df442b832f066a261c01bc78f12622162002c06f000206240328037029600140ca819303c619920cac18908f2096a0c9c35702d2014c039818901fa0f0c23c83bf016a02c40568461107e20540ff802b0631052e0008189000e03d623c87ca806f019400380370f8d01961ab806f000e05a405a80ad00a601940b787c301ea25643e2896501460f841708333095a262c3e782d505be14fc3e685150c2d03d60038169016a02c4056805308c207fc28381fd005606743bc87c100e2078c07e83bf07860c4c3e7406586ae01bc000818102d2014c03980a30952153c24a803700ca1f6c1ea895280cb0d5c037816900a601cc05180370952153c24f8001031211e403980ad08c220540fd85070402074c3c2403786ae01bc0b4805300e6028c256853f09b2145425585510a36138426384a90a9e127c0008181031202d405680f505c20cbc199833505aa052c16f8931032600dc03287890292267a01bc073100e1df401b8149010d01960398053078625e418680650636261c3c3419380a61f6c3f387e50786185a0a5c001031211e442140f580e60d5c0b48461005e11e4402825b0e9e21041be83e10dba07c4194832b04da11d407a402f88c200bc3f1406f800206040c4800708c202fc05d87bf0fc61fb43ef877b0fd6141c49887dd005f1fa413583e106fa1b72000c001000e05a4056805308c21e943d58073005e1ccc03787ad03fe00ac0d387a903c6269c3de8227029603f405d87f10f5d052e05a80b1077e0f0c18c87b681fb12340e8406f800202d44e980010f56087c399802f000e1e94039874b02d2014c230806f0f720df41f086dd08ea11e413687b313221e9c05f80a30956154426384e10a3607c4194832b01eb100400582db05ba23cc0a5813280df02d4056805305c20cbc19987b7066a0b5416f83c30f6a00dc18d830d0a22153c28782f0805f02b4230819d034607fc3d64001887a10cc07a8001005e064c0ca828b04ca072c12c80d904a6089405a80ad00a61184037826b01fa07540e783bf033a107c0ff897481fb05a426e8523098603f41c883930d6d096600381e9816a19620e5c253044a001c0b480b500a6078c0e587bf0f921f1c3e082c303fa09642b484b10f89072e0f18253044a05a405a805300e607a43ef894f12a6068c135829d09fa13fc29f853509b2105c0eb81cb0fd907a60f1825300de09ac33281e9058601341c7869a83d3204c0fe87f280df1184037868e832b00040ca87e31066209416181e885270f8440a419581ea00044c880a90fc215143ef419383260ab400080f5015207a44c8819483d302a41198824832700bc07a843d08660a2c1328192832b08cc3ef419384a626d4148806f88c20e4c346406b852a26d2017c0b5005e2142026c4610d320a64363402f80021f6c07a8991000b11e44024001809a07a40008005005e09444e88802805f001402681e9000226644ca806f000e1f0c05f8169016a014c0f284f90982052429a877d095e141c05187ff04462142002c1e9009a2004000c0bf000e05a405a80ad00a600140358413005e1344269853f0a6a121c24c84bf09b212bc00080690392071c3e3807301b2028c007834f05aa15da000c0bf02d202d40298001000600c407c81930392028c1bd834f067620aa0c9c0b50162014c332821f12f20dec1df8317105100be0358005017e05a40298191028a065425d84c10a9e14d424a84af052601a40178031006e02a40568781104e064c4164293817e001c0b4805303921f1c03980a3105a25b44d68830832b05a405f819508ce11840028251054a11ac0c6806b05a6001c0298293072203e406a811b0f25104e03580bf000e05a402983d5092a12642a7853f097613440ca87c7052705a406c839101f101ae0028251017e001c0b480b50162014c4e887c900e6))) (q (q (ReplayFast.packedGroup 6 0x605a8001083600340c1849302550276054836a806f269c0068183000602ec023803706fa019201bc479006d019623c8856808f210c3c2837d00c900be3bf881d06fa24c440d400d800602fc00087df001a24dc3f0400d800602fc05d877b0fd624c400084930fba269c01787ec8007000400380b5000600343e782e10d920c4a006c003000e0004249895902d202d40298129008e06040c181cb0342028c2558551098e138428d833b0d920034099830b025d003619d82e102560c4404e80d9026e09ac136874f10820f8412c8329001a0b6c16e838b08ea074c0f843118f7a0c44423433b8f6e206441f831181b209ac09b430b826604d406c826b0f6502763d987b9039e0962023c0010926011c4d380b50006072c2408223013a24dc4094047934e000404e8003034204a4003849312b205a402980a3008e24dc240833b06160b840038001092625640b48053014612ac2a8851b02520c4412c8836862302d405882d506210cee0018834861700042498812808f12ac2a8851b09c2131c4ac8169008e04d4099800b025609ac41f884705c20964420404782d202a40568145025607d423c883f0fc60b840a3814910821e6c3c283e1008e0ca419a809483eb1fb4423892304d6080409b800903dd04ae4ba88148253000c0958183025107ce1be891c83c311e442941cb83960884111883f0d92211a0e5c493102a20643648228826308a419d412b825600042498003009e001c098818b0396120411181a112b205a41be81e105c21fa449687b883c3000c0038001092625640b487e7125a1eda095c12d028a001c000849312b2027400181a102d2014c02781310316072c2408223014612b429f84bf0a2a12ac2a884e106fa04ac17087e90f72051c0a487a10f162624490820103e504ae09581690f6e0e4c1ab41cb813a0004003818b126e000c05a86c91069068605a86f88263000c0c48129934e04241be84791239042641f82e106fa2102027c37d1341000e0038001092625640b48053134e0d4c00187d70f8a042411180a28007013c001846102521b7409889a7000e26940c54129809e04c41a989a7000e0004249895902d2014c0c584810252028c111830b025f03643d641298252013c0f04129809e04c41a989a702560c2c0d0404f8262013c4d380010926060c40a884702521ecc1bd884107c20df43944003800604c41a989a7000e0004249895902d2014c09781cb0146062c0fa8480839704c4027809d000e0004249895902d212ac2a884c7026603640e587b2825f000c0988353134e001c000849312b205a4029812f03c20c2c051433b902a088c423430b8002124c0038169016a02b4029818b0902088c3d6837b06fa0d5c40d84c1066614d416a82df0a2e0c2c18d881683c312b429f84bf0952153c2668131013a0004003816900a611840c589370fc207840c884d703c907860988353000202d405880ad06fa1ee419981e105be1ed2098c04f06a6269c0038001092625640b48053031220544238223014612ac2a8851b025225a44204129800e0004249895906a605a4029804f134e211c40a8223014602d405880ad0666078416f883c8007013c4d380070002124c4ac8053025a04a4098818103061ecc40a884706f6088c39483e1000504c64d38131090206240008493034207d611187ad06f6105439441a18262062404e8001126e0d4c003849312b205a402980a3095a14fc25f87b103270dec1ab4131828a013c1a989a7013a001c000849312b205a40298815108e1f8c11181470292028c3cd87850956262449085510fea080424184e10325013e1a989a7013a001c000849312b205a40588053051608a405184ab0aa2131c2708109009e060419d81a103ea04c44ba800901ae03640f787910402105c0ae87a904061dda0fac0010926001c0fa433b92b207d409b80d913b907d623c857a834305140038001092625641a9816900a6269c11480a30212013c0c081f5095a14fc28a84ab0aa2138404e812d12ea107419d848d083e0d0c10081ef03e606843d44343816a02a405684690126026400c804b06660d0a246c989083f11e43c7433b829a0cea0f9c0070002124c4ac81ef03e606843fe83e10ff110760588001013a269c003849312b20d4c0b48229015225d40ef81f506ee212220bc43d086614e418cc8fd04c104261a989a70002001c05a80b1015a0c4c19981e105be1f32027c0010926269c4ba804f000e0004249895906a605a402989a70452028c255855109c2131c04e80a904d604c400481ef040208ba027c0070002124c4ac835302d2014c4d38229014612ac2a884e1098e027405480b1015a0514084804f0eea0b5c13581df026e002406b81ef0f3a0804025809285af1f740a38798809f04240a281f5000e0004249895906a605a402989a70452028c257853509fe12ac2a884e1098e027405480ad082e09ac16b81370632002402781ef0402024c3c6441783ea0004209c49310390d5e02980f8863305243ee87d90342080c0f74109934e001c096828b03160c640a38109067711e43d1404f8002124c4d3822906a60274003895902d202a4058804f008e1dfc0ef87868633000424989a704520a2c1a9809d000e25640b480b5015202c405687ed0fba077c01787e505be0cca16bc001092608a40b480a90162) (ReplayFast.packedGroup 6 0x14fc25f813506b60b7209ac05303ca1eea06dc0090132124c02f802f000204d420d813701b604aa09bc843061a034401a81ce81b7118406d4135801611e406ec84306b620fa005c00b10b20d6c4294047903a0d6c40c400b86ba0d8c4274009805e0004230800905560944005841b008d002e004809900021184155825d04a2124c017800b008f120402380090132000423082ab04ba124c017807300a61eec3d6803504461ee40518259065212aa023c07301b20dec3948415132d002e039835d103a1eec00680d906f61ca40f6899680130264249802f00e600040298009083604c405184ab0aa2146c005807300a602642498009083604c4051805f005e0004230804701b709ac2ba8479122a02da004c099092600bc039800100a6057409880a30956154428d800900172054421830d006a0964420400980e6014c05184ab0aa2146c27084c70156026402f802f08c2011c13586dd03be04dc09a847908ee212c005800901ba036c3a98859065a07bc03283f507c60784193415d80e611841b0835d10aa210c3a8881d05b2088413580a30dba12ac1ef83e308ee1544263851b026e057409a42dd83ca1eda12cc2d904b10b5e39c829387221ca2006c4610019089e1bd80f8808f11e4023415d86760c9a04cc14f0132118400082a7056e250c017815d044e20340688035083602dc405848100fa162c1f087fe844f0264017815d083612042308001054e0adc4a18227106a20e417080d1106e02dc03e858b07c2204a113c15d0132118400082a7056e250c017843908660c0420d848107ae0f0c41c858501a202da0aec1770132118400082a7056e057441a835b107107d60008461054e0adc15d87e082bb07d404c848108c2000415382b71006000404c84610556094415382b7055a0aec0398053044e0f0c051815d0952078c2a787e10fe613341ca819083eb000404c8461054e0adc1ae883882bb256c05140998132210c068802f0002057420d830d02ea20fc03082e1039f21040e780b683c30e2c47941cf80fa0a4c2c54175861a201421c843306020b720aec09910862014017843908660d6c1ae830b107d026604c814f936e037e1a5841a8133037c20d831102ea01cc02980df08360014051814f060211e40ba807300a6028c25585510a361384263802f08c22164023891d01a209ac0d181cf064e15d409a81ef066a020c0a2820101321e3a0a7c005005e10e421983d703c20b5c255855109c2131c0ba802f00e611843a98859008e034413581a30dba04d409b81ef0db611dc0fa80d701ba036c10083f5078223cc3d1814f02ba1e3a06fc0df000a0d0a1a9c47910b10d0e23c817500e6014c05184ab0aa2146c27084c7005e11843a98859008e0d64032826b039e1b7409a8137064e0f7c1f1847706770e2c06e80db11e5037e0ba802f00e60004029836106ba0d8c42a880d109e089405184ab095a154429f84c70a2a072c4bb87bb021e037a197c5130653154428d431380fe0cba188c479101d0c2e18682dd87ae0b5e1e1840b0e8104563c285071029037e059843d0866037c080811504bd037e0ba80af00e6118401380d301be07fc09b813304d60b5a16ac0a312ba03e20f8c07f0665075e4a180b682531fa427c87b881fb1e34283881c81f72084283878e809f014c1e181e301f9011e254854f092a208403e883b101e0f5407d403784a6122a017c12903e200bc01b804709962092023c12903e200bc01b8001006a210c49b8838805f07c4000804f005e02fc05d804703070b7401a82bb0fd500be0178129009e0c3411181f105c226dc0bb807300a6028c256853f061620a426c807f03ae0cb41ac833305aa103c0c1430b825226dc0398177005e013c186822300a6028c256853f09b207c41708001006a075c427403580fe00d20ebc2230002014c230880d1086068c1e182ab04a2075a027c12903e200de23c883100fe000442c803586b2034401b8332805f07c409489b702ee01cc0008461006a0c341858493009e205415582a7099600bc128825d055a0aec3d687dd01b20dec27c8997025a105436b430b861604a401a830d03e20004230802f0622001411382a710020adc401431180fe11840ff802b06620cd4199835903f6080421982e108720f5c4db817700e6014c05184a90a9e127c018878d0122102c2078985025a17b2186c481108d0c2e01a81f105c204a44db817700e6014c41087ff102a089c0178489097e000423082ab04a2245c3d689ab10250b760d08931105900d60f88129005e00d4044c49312e900be03f800108c202e405d802f03fe007c05b8359105a141c3c6403582520a2c00281f1136e05dc0398053014612a42a7849f08f200d2018c031011100d603f807308c220840fd81ff040200ac0d383310ffa0cd44a5803501121e3a0f8c12906fa07c442b412f817e04bc3f442db815608ca0f8c00108c211e442082a7106e0adc41541d39336138a0e5c3bf0831068605d87808307014c28a830d0636209a097c2bb1055000e230807d03fe007c0014129935a04a2001c46b08d2118403e81fb03fe02dc0d380028253001c04ec37d10a900de01080b6800f0d8420d4003818e0872000c0b5000e000c05d80010ef21f4c498841b0625000601b84610002003636983910db100060068183016a0004135809d1085)) (q (ReplayFast.packedGroup 6 0x2640ae404f88c2001400082a7000626f43e34047808e0014001816f009e1034240404f81be011e004846100f600040a180d3004e251c0a28927000a014c15382ab132207fc156825102ba01d405184a9095a153c29f84cd097e064407b87a68013013c0028003000210f42198461054e0aac15b89c704c50016004882500120014023807f00021184033814300520ccc1ac835280cf01ac023c00300020d840f8802912161f1a002c00302de011c0028493005e249c0e78047000a124c017846100f600040a180d3004e002405789270452014c03387b9103601d407d89b7014503ee02f80b980a612b429f84bf025d019e0238005092600bc230807b0002050c0698029004e002405789270452019c02980770dc2000c0b7849300be014c256853f097e02e41f081d5133902e602f885310b60f4c18a400582fa0024033896b008e0014004804f069e01dc230807b0002050c06980af124e014c05184ad0a7e12fc02987af032a2002033c0470012000c0b78067092600bc49380af039e08a4017846100f600040a180d3124e0c040a5800302de014c05c8077014612b429f84bf0326036e0e587bc8173014c40d87b900ea0dec16a406782fa011c002800900d601ec49380af08c200040a180d30602052c02980db014612b429f84bf00ce011c004800500d6249c230807b0002050c06980af0602052c05c40db88660c0421c83d700ee215c3dc898f06f6160a05cc82b0d121ebc06d8077132d011e023841a815f000405f896f0341019e11387aa809f000c3e340478012002e1ae882c8013000c0b7800108c2019c00587cb061a01ec0a1802900120f84420833306b2210a004c0090017019c005800100d600d6235846101f500be00182f08017019c001816f000205f40178493045200d4005804707c2075c426835b10a900d605980670926013c4938461015e00040a1802701a6251c0a2834b087a10cc0ed825104c204a401a80b90f7620741bd8075132d04a6055800302de23f411982ad02ba07841f0812883c31ef427c87ec82bb1eb427c87dc809f000c0b780010fa61f5c01a8964805f000c0be80af00ce05bc0008461000a013c005815d124e050c01380d303fe011c1f0802f03af0b8401a884e805f00bc05c835b109905763e9835b0f9d013e0338001009e00d41a9404f800605f40338005015e05bc0008461009e249c0a1802701a607fc01780bf017625d40ae83e10fd205643c5404f869602bc001816f08c21f5c3e187d112ca01dc0fe850703fe1f043bc819d0176013a017c34b000605bc029802f00ea028c256853f097e075c1f0880b032a1ee20ebc0530f7a0654407402f869602bc029802f0ffe1eb403b8253014625744ce41cf82f21ef43dc81cb87c21eb20cac25301ed05763f681590f1d03f61c8872680d7000c23c87d680cf26b4421841b00ce26b405c800300021184057834b06c205f403587d310aa249c0a180770f76034c1bd86d3053603f2035c00302fa0d8c1a580b3015e26b405c800100a6118403587cf00ea0884493814301461edc06984ad0a7e12fc07b815d04a6202207ec299132d019e4d68067108503ee03d89470286007407080fb016d019e4d680b900ce106a05cc003000202fc05d87eb0f1a05643e94067800605f41b1834b016602bc033822100ea26b4000805308c2028c256853f097e02e40ae87d3124e050c07e87ba82bb000c000805308c21f3c49381430f6e009c069812f83aa03da07ec0d3044d02e60338075044205f41a58053014612ac2a8848306c60d8405789ad01fa02e442a40fd80ea000c0b7800100a611843e78809109a050c0d1832501a6038400780330f3d019e4d6841300cd03ee06280cd02cd0026001800108c21f2c40a807b0011019e20d80fb015e0d841b1806700d600bc0be8225017103ee05d80fc817301dc1a5800300a6028c256853f0a2a1f4c0e5892712ee1eea035c003000211843e780091031019e001800108c21f0c00487fe805f000c00084610fa2206c004c9710285000e000802f001202e405f806b01f606843ef882d00f224c4097815d09020654414835b000620441f080670c3905761ae82b903ad03ee0358009017e07d2035c0fb005e002405d815d039e01ac3c2830d126221041f0861d01f60574186802f001202ec0e78785126221041f0806780ce1c1a0efc805061a10e421983d7107e0f0c3a0406b88c200bc03580fa826b043413240fb82ba04d400480bb022a002405d815d08f203ea0e7c353108505764d68009017600bc230882d108603f4035c26b0c060024017846100ce1b2a026c06b0099053e17083d680130024017800108c220b43a6815d029e20c42658801032a20a44b5835b000620441f086dd0c3a09b40f1867f0e86273c124419589962004418846b087210cc234846106020f0c1eb87410db6186c0f1866503ce0f840f5882b0ca224c410c415d801204d40a7c009135a20b209bc26b04a61a3a09ac1951049036e1bd87ae8133087c4004009829e05dc04c849300be00bc03981270002014c23584610012036c15d82a705560ab4128825d026e106c240815d0446028c256853f097e04d40688035016e01e42c5816307c2159c3f481490f150576000881d0fba1eb406880d9016e13e403c81490efd04de0398053008e002c11180a3095a) (ReplayFast.packedGroup 6 0x1d643b1825306460f840048773135a0d12002c003000a2104000876900f611ac230800d0a0e07fc013814102ce045c419400d824e249c21e843304ca08ec40a83e1001a0c32005c04100f611ac2308106800b0014064846b08ce002c069400980121a5a005c1230009001e0da88f0800b000402380ae8007000c2498005013210641e687d4800b001441980050016001a032c0dd0ed10016003806700ca0474085843d08660984002804c80cb001c033806501bd019e02780658006017c0038493006a11ac032846900ce086c01f80cd00d9019e066822e806b033401a823280cb047402f843d086614e40858260806b00041618766800f001c41280071056000c003803500ce0224027826b00ca032c02f806c80cf0d4c01ac9ad006901962348461008200fc4c080450eea0d1c2dc85bd064616da01ac82d000f000c249895900be00040bb80070ed2210440a87e301920d3c1be800d061a04c41f08587013a20fc12c851b0aa212ac05180bd125e1e12006c9ad1085001e0038065135a2152003c003001a02e406482330192124c235846708d20b340038035043608ba01ac0c900be24ba006c003135a124c01a881c800f017c13385388007000c00387c68017000408e8768800f001c001882480130a440334007801a001c000800a800f00240068003087a10cc1be8007026a0132004c467000611ac1658009001a047405c400d801201d4032400b801a1dba004c0030012269c234846b00fa11840fd81ff034e087400f80010eca030400580b68013000c004882a801b047441b4009800601d406d800d0011037e2358467023a0b2a004c0030002002447d810d000d036e1be80070002264a03ac46708d6000c167804f087a10cc1be8007009a0444132404f80021d92006c37d023a001e235843d0866119c12f82cb0099000e001800703d21f2a003c003015a000423080070ed2003440a804f03fd00360038075061a000c420800d07c2036c00087690316037608e883281b702a40c0809c81a70b341194075934e000a033c4610d2a1a3c191868a806b09ac01a400d80e6000c05a897b0836052c0038841100a0c3441f825b05b20f0c00687b301b2019c1f08815022a07f43fa803b01a5019e05a841b00cd003640280b508360c3441f83c3086610e41eb846b03021f8c1be81df07c2205408a85070292058c2ef40078006001c05a841b00c9001e21e8433000e0994001818b06fa065c0264007800602d420d846b087a10cc23381810172044412f82cd06fa0132001c00300ea03d43eb400388c2000c03e81ff003e00040068769019202dc003830101b9001e00181e7001a04540fe87f50076201402b807506a20c34420807308c201f40ff819d107e0b641e180070f660364069c00f090615442898976800f00040038768809f03240274007800601f4230800703fd0036230800300fa07fc00f80750172032400640b9800202be23c877280eb26b4001802f083602ac230807d03fe013e00f800d802e01b2003c027003e10f4219811104be0402001c0010006001c04c800d009e01d43b48841061a03241f08833023a0276000876906020184084806d008200fc4c087750bc101d6032826b087a10cc132846100ea0df436e80db07c2094c407407584d611841be868e809f00340038099009e210418683e100cf0df40ef404f801a001c04c80030012016c033400d8256001e4d687d30006001c4d68843135a09ac04e800c801310f42198265000211843b087590ed223ec09b4007935a10f42198265000211a43b1881510361ffc3d6805b0192094c0038363016e01e42b8856f068a0c8c2b640078f5a20641bd837d0d61000e00380030132013c08580070006026403a8301009e02bc42087e302120c341f08983001217840a48784815f026423c826b060211843f681f3130600242dc81490f1d01d6027810b086610e41eb804f08d6118403a8841100a20fc186817507860f8436f812d020a17b203ac05d00cf10cc21c83d70192019c03a4099854a040a03ac47910b5019e1ec891100d9013e00084610ed21dbc3b9826b07c223ec36e40038006042c023c9ad005d000e001841a806b0df4006402f80021dc2003c0070255002601f80c900ba01b2003c9ad1039000e4d6881d00060b6a002c37d106d000e233800108d60b344f28001000604443b44003800209ac08888fb001900060048005000e000423082ab04ba000c0bd87ae800f013c00282bb000d00260048005124e2644003c927000605ec0b887a680070014001802f008e00d400384ca806b0014001802f008e000423082ab04ba094415382ad092601fc15d8067128e050c03a8035028a034c1b0815d04461202033c001000600140178099008d00be0028001017e060a001c00500ce000423082ab04ae0a9c249846b08ce000c4a3802f00c7066c169402f88c2000c00080050556018c15d89a88007000c01789ad0fa501d6230807b0002050c0698027128e051400282ab04ba094415382ad0926017c02982bb006a0574055834b00ea249405180b90f4d026623082ab04ae000c3e44067800a10f4219804700ce249c057806b835e19b415b826280cf02fc002800313c21efa023c005000210f42198461008e0a9c15582ad04a2013c03d8927128e050c4c88263028a009c06982b703fe)))) (q (q (q (ReplayFast.packedGroup 6 0x2be030805b015e0b120c1c01103050c3e05381950459021e0a880bd010d05c605e817085e302cc053836b05e10c361db811b887e0de2044c0b3014e0dac044805b10d2022408d430180b6218a170c05b10dd046e08d82e08423084414b40898572022403088df0236223a167c549052d022616780b3014e0184044836b05950226167831b023622340448886859f0ddc167408980b6022418542cf86020b3c02d808905722224185c16b058b0afc0cac2c503290b3e05980a7059d0c0615c837711150bc6030805b10d50b9647582e383fe0a5a170c05b10bd02e6053822e8017002c05c42dd8852057216dc25311c90b5622d81130a810b4e1ce83f1027d0b461ee83db07420eea0b5c0a707ba1014117407380e605aa167c36b11210b3628181588597237c18d88dc83870ed40e1417182a205c20a6c2cb113a053443942cb82a2051c43842c9880e02441a442c78a860b0e281814a82e305c404342c180be231a0eac46103a907be14481ee857f029c11942bb80be016c43788cf03c623120e1c011003e070a15cc0b3014e0daa155c43f088606aa154c28101e90a9e1418472854b0ba422242a1818223fa0f9c27f03e50a6e227845a84f70ff413d4141873a050213dc2ef0281058e13d8123027e109c216845b120e058a13dc4f30a92058c214845a84f310241cf83e484ef14a413ac537084509be073816282bf01e403d819b02bd09b60ae826b826a153422d4261889a092a12ec40508e5008e03c807d043205dc202802284b7048c2794259846e057212bc38b0495094622981e188b607842a4424f8a86140c085424d88a6092e223845c84930f1c222423b873a04fa011c0130046070a114c1a9020505a6025809682930d3416c8169065e052202bc057033e0432113c18704ea0362110c45508f5085e1ce88f08287050c109c8ef08b506460c883e68423108c0ffc4910a9107f6088849683a7074c0cc41fb874e1164222409b8776100c202809a83f30f9c14581e701b907d610780c5012d07ce14f823d01b907be048816683db103c21141e9881611ea0f2c11703c3124421241dd87de07720efc3f90229077620583e883b703cc1bc41d7874a0e8c01641d5850211ca0c8c9c90a61005600a81c082670644099808483a3012c04a41cf880e0d1a0e5c0ab083503260648045808a23fa0d7c17904a603da0cec20f0339068617282e30889067616382c108e5065615f847283270a9c1548283047a241205bc2a1016d04ce4c684ce800b0014099418b847209ba061c0c306d5062609d897c8307007c0e04181828a03a20bec03300d505de10b8471042505d61fb811882e3128c09dc13b01d105be02482110682025a0b5c0bd130d00260b6800880d305b41ab403180e200c2029c05300d104ce0398132810b01c4042416980b20c3a07cc05703a1015602a80f881ef015407b408780e2021a0b1c44b04990576225824a82b3112c127414b889609220a4c0770655050e22483b0828311241d6413f88920eba08cc557023104f62ab851e801f14fc007413b8a7e12da037c54f00dd04362a7810c826f143428541358a1a13d2098c50d09d904be2938524825b14ec299412b8a7614b2094c53b0a31048e29d852a82271584089411f8a461352088c551022104762ae84648233155423241178ab6119208ac55908c9044e29e8430801f121c00741118906003a086c47f001d042e22589ba8213018447b409b80f2026a04bc079012d041e02f81da820b01fc198410380be0772080c07d03fd03ee03e81f881eb118413c409580f20252049c0790125037e230827a81bb118413b40db80f604f206cc07b0275034e03d814081a3018418b400b8642002a065c00112e5010e0658042819b00043b940b980021dba057c0010ed902a6000876a814700043b1409d80021d7204cc0010eb10226000875680eb00043aa406d80021d6a035c4970aa212d4074406784020702032c53b09d5011e203821480830ed417f403b8a46140200bc2d108de0b22005c003087a10cc005892700d5002e00182bb00ee118402382ab1232246c0568169031200ec0fe8507126a0104100801700da000400587588077011c01d800313a2003401f891b123201b201dc0650206000c15d846b02c600ec1be85e102321dd201dc00111f600ea032c0470006274423082ab016a204c1f0841b11f101361c88648808f10f4219804704c6044c00680478006118415b816b054d00ee000875d020611ac0b1875502921782005c0010eb61d7447d875f0eaa036401d8149017a0214099849f000b153c2624003800a000c08f804e8007011c00680030016016c02680a900d90136001800b00b601ec2358461128e050c0708167018201b2023c0050246013a004c0d501ed0016002805f0006249c03d843d08661184004817f0286009c18c81da80130014249805f0006249c235843d0866119c2348009059a098409f853913c50026002805f0006049c004823b03b6005c013890b015201b4002849300021dbc3b1804707c21dca004c04d01920022026c02f01a200261338232800b000c03d8461000a05fc0a180270012010623081fe8013000c0028927087a10cc132800100ca118403d817f0286005400e80cd02b2049c11d8927001201b4006c0010ecd0026161811d009a000423487610ede) (ReplayFast.packedGroup 6 0x2d41ac80af01b5072614b88f10a8610b416140858cae1d140dc83fb0e5e0214228842d11e1071e11b840313ae06b404241c3870e0e0438c41bb87120e042f040b1871e02c20d7c1af07060e0439041af8e760e1c38d41a787260e3c39841a383461cec1c285e883470e041c485e2830719c41c1867a82b710fc21b8182815f01fc057802d05be0d240ad8378833f03ec482419d833a169c1c2867a833b0e041c485a480af111c02b41998d7e0e0435c418d831a1b9c1c186ea831b0e041c386e4831306e42f941878b7e0e042e040bb88c60de4073845b0176150a0c1c1d907ad0606223811506da0de407382dd01a501ae0c7806a80af034c08a842900ad05f60d985fa82f705ec2ea83870bd105ee1c583890e4105e613c874682e305c41c383890b9d05ce1c5859282e31c741c585e482df05bc338838b0b4d05be1c383890b4505b620882790ac60882030c06101f505ae247845a82c70fc4109814080c30e94030414d846e0b5209dc3930e5904ce01580fa82570c2422d854902560f1205dc5030a5e02ec0ae40bf817e117a090c461054d047e0c682b2822306e4086c237029503e617382a481ef0fd41f9862281b309fc11e829f01e903560d6814a81a7112c22e40c388c208f40fd40bf846e0b1a05ec9c502ba08dc349406f80de116a05dc42d07d502e6076802c816707c41ac834881630e4439240af85f2076a053c18f072d028616883bc813f039c0ae409985160952044c457052a11ea043c18501c6036a042c2c7052d01de1c9872e80e314bc13a4031873a00c2037c2cd0a8501ae15989df08b501a61f886f280cf08ac10e4061834e0eea02fc40b11d9017617d805b837e0eea02bc36d02b901560d4810080a7276414b405187ee0fbc343404187ee058a018c3f7006100a623080d30052251405a81f1030e000a01cc03f054100de16f83788067039c0ac4031836a04fa010c40b0841007e1718424803b0fbc1fc83f70e4500460d480fa8013017402d8009013200c415c889b06162252007c3f70841002600e80890062007c01b803b00a6048402d80210022002417f800f057221741a0805b058a219a007c01100420bfc19a80d500be016c01c800f02e22182007c01100420bfc19a80b3014e016c028800f06d6218a004c12101aa017c02d805100aa01c401c803310da2194431834d05b205b40a880bd01d201042598955021a0734004403385ee00ca007c03900e203540b680bd001e021a02ac2b900b62174433805300220bdc0fa82c48077008405981f0801f128c4c6895f007601540508303001d00de15c803680a702c40b98002807712f401d84fa806f007c02d803710cd010606a818880770c1c02a4037803e00c4090808900b60ae418082e102da05ac05c82bf05a20804156820d10ba00e40a880bd026500ce05980a706d1007e15c801d01120004018812100be018400f80330176233a019c0bf063600040208053006e00cc01d403780020f5404f40338066000406a8495092e255449c8069006e0c0c1a0833d058a236445f807700ad014e05f831b0066035402888e705762314029819f092a125c0358955067a01a4474830300ee0442020c31b0002029c02088e702de236c106830e80830c6c00081c300770c2c46a401f863600ec00f88810386221200fc31b00be007c46781c31195007e0a88071017e00cc0288011003e01bc0298041097a26340338084808305b405f803301aa002403481c9038e0c0c183851c807702fc01980d500be014401d80af119e0104462403b817e017c43c887707aa00ec24a40af800202bc05dc30b058102be05f8033000203540288041013f0c2c45f406f82a205f2020c0710081018618d803301aa017c02888b9114e22f4030887500e202ec0e188a30083067c02083d5060607f2030c0610386228a030c05f114e00cc00081e3033e01ac1a082c5115d01060cf81e300e202ec1ea849512aa121402b8055060a027c07c403b92aa00ea018c05b00620ae4434400f807201c406a816d010e02f4251849f12be003c03781cd01ed00c602080bf01760184469887b006222aa030c0b3014e0dac02080bb10fe02fc459805b001a0182035c0a70042004417f8097006e0eac10084b9023e06ea030c0a704660674117404180c2017c02082b90596232447083d503862302020c49512aa0074044805d0572225c06a803b82f60dec02a401d80c2007415c88de806f029c0088181012900c605980c2803b0484178808900c2074c45888ad003a02e410780ae803b018402e889301aa017c452803310e602ec00e8031094602141008183114201ac1ea4031803a018402e889301aa00cc09d401d80c221cc05d805d1126035402f88a5006602c4053801d028a053406c8269008222d40bc822504a606bc01b84c303c600ec450829d055a08b41008207006222a2020c01d0162036413480a700c20adc11388a9104600c602f8061114a068c10f80bb00e2014401080110332138c273899b001e129c1ea803111420cd417688bb008222da0e9c2b90622074c15c82f10112018402f805d11be233444c80d5057e0ab415b82db09f105f606a817c83a70ae41788089017e02c4053806100be0074008814502a2051c4668883113e024c06c820104d20c444c48209118623441ea819f043e074a188c06111ad)) (q (ReplayFast.packedGroup 6 0x19e2059c3ef0165051e36783890b6d01a603486f4821f051c0874185835e187a071c0eb01e200b2033c24101c500961438066802f099c00b4013804a004a0a5c1851255037e14180de8037112c0a540138026006a134c44708961a0212dc2b5057a11ca12ac389014d094e1c48114849f0fe4210424983b206aa0eac40703a909161fd811484870fdc2058277027108ee01f81248453068448140e381b207cc14f80e304520992106c28902c1077e1c581de802300441064239880a0eea118c40b07de1082117c2eb06420502116c3cb0491089e330863303721afa03fc40305ee01fa112c07900fa11b4237821a8443063c0e4407b80fa01ec11e827c82ef08cc0bb41fb881607ea10fc403076d046e17b811b01fd06be1f881ae842f118c0cf4187830e0e241c286ea8387118436e40c5870e0e2c2dd406f838601bc39c405b880a0bf402d40958436031404a4213874a06f407f41bb8376179c1c287388423101417b8091007603bc0fa420f871204620a1c3f7028503861fb80e0841b11641324209847207ac139408f873e102404741a9851a0aba0cfc1b501c1034620182f7076d025e20283b8807f00fc04b406d86b60342014c02900d9041e0d48106829b112c0a6419787f6067a00bc1970546005a0dbc1b70215014e223838b00a501c603883e482ff0fbc1fc8614819f05fc03d80cf12c5080e2a5812f072d00260048391071e1602089c239022508062818239013e044a0fec40502360eea0fdc3fb042107e62a481938922060e1fb8020801300242bf41418122073a02ec40700b904e61f8814081ff100c4eb40c1880a04e2045c3830229019e045806680ff01e403f8346815b03fc131401b850601ec03e80ad0326006a04bc0c1012d03d607a818282730e940de83b881bf00b409c80de804f08e401341f585ea0dc41bc41ed83da1b641c186ce83db0e041c386cc83cb10041fa86e8804f0a441384015804e0052082c10507460b7c1dd410f85220ac2072c13901ca043c0b041dd88b2069c22241c78362042a0d3c23f048200b20bec387072d05761278296827f0fe40f24085873a09ea015c1e706420faa003c007005604ec00381c680df0e0c38f4007827e01bc003874900560212003c15d027e01bc1f8839d089a001c2fa815d089a04fc0dc83f1042d057603781a70e7504fe0378683027e01bc313867708a205f209fc68500df0e3c0374123824604fa037c06f02ba11340f6865307e20e740ee41ed82ba06e41ff80e100dd077600385f280df0e3c037412382460b3a0edc1db052d05f61f8817d042d0536229814c83b723bc11d413b82761cd20bec1b902f9049e093873683a7184c1c18618831306d40c441c7805602c20d7c1b5021a096c11d40f986c203e40f8412b88a204aa044c40b011104b60f681ff053503de07b812d0c51052e08e8135029610a422e419183220fcc1fa864483231c7c2008656811f064422d40198806006404782fb007504ae1cf84090255006e03d801b01bd05e606a80dc805700ac099c15d026505a6077890102d205920b6c0ed06f105761c8838f0ce904ce33d83930ced04b6200867281eb0e1c1c0866e81bf03d406f807d01a9048603d807d01bd03561218245005902ce22584f0815f0e1c1c086aa807702cc1a3402b80560bdc05a802b0242112c057838f00760e1c06a403b85ee00ea093c39f082207e411040b987de0fec329402b806e00ac030c06f024100de1c7812080570484015828308c200dc1f6847308fa0e3c03080b587de02d2030c3ed068e0fbc0304037824200dc1c7839108961c3c1c38052806f00ac0908403006e0d1c23e838f0186018604780790806162403080b9038e1aea04fc36f085e027a090c07707de048420582110e7502e621f83a5074602e41bc412180ee03ec0d340fd86ba0daa061c44d08b6030c2a4403788060482015c02b006e02bc1c7865501f7102c1f7821080770e44387402b815e00dc01583f5089600ec06ac11701871244010403b870e0e0401d8105035e1aac17382df089a08dc1bc80bb81ce09b201dc283007605e4037c3910e5500ee1c886b0805704cc11e83f505061184190847d08e6100c082802b05ce03ec06180dd051605b41c780fc806f049c057806f02660fd40ae844b0aa614842af811d026a045c0968283064202ec11b803b006d027e04f8378807708dc20182f7007603541dd40bb81761ada0c0c6b707061ab20aec1810362057430c4181815e01bc099815d0e7602fc35b415d870605741c9871082bb02bc03781330506074c01d81c7034d04ce0f9815d026604120bcc1c7007710fc01d415d85ee100c030c06103e501be03781278c9a0e4c32540bb8816077405d83e503ce0a2c21580df024e0dfa037c3f500de0a0c225811d026a118423e817908e608dc201803782ba041407382e7006d05e62258117025a1184190847d08e6100c08282e705be06040bc80c30d8501be141846100dd074e1c986b28177102c1f2842708f501be190847d08e6100c0d78313020a1134055836100320b9c16f840b012e08c41bc80bb10fa039c101806e839b06c408640d388a6034a0e4c1190a0a0aca0cfc1b901c311340e440db87120e1c2e940b587f20fec32340af80ee0e3c149407780ee1ce201dc2f706f2100c01d8441074a0ba40cf81f101c2) (ReplayFast.packedGroup 6 0x5ea036c06d02120f3c0d040eb80fe0bdc0b640e98e1e0e142e440098012046a06ec1a50ba1031e063838707060e2c2ed40c788c6087c15a83850e29002603f82f7080607d401d80490012084c04980ab018e07c41b340c5818a051a05ec3f90d5d009e013810f138900ae22382971392050408a83850d75001601580050d82015c2da869f031e0e24101829680af00ac00286b5000a00ac360805707021aea02bc02b000a114422d89c9015e1abc22380570422091431b405780560014228845b0a9a04dc05786af028200ac002869f0cf209d408f8056815f0fe400f40a7818206f40fb83d103550016002827b014e00ac14b85430a06118c22380af017a035e06e8389070216ba067c07f023603fc07580f103ad02f60778007023606b405e83810cc2042c34840bd8cbe042c34740af80fe0bdc2a185031392084c10880af01c6039c1d180ff035a05641294005819e09ec01582970a8615044e482ad000e02f40a28005024502f623183810332089c0ed40058b52140c09786630c6a1a4c05e8209036e07ac06b818b01d20a3c002412f8402197a091c69d0402196a067c27b014e00ac06740dd8b620e1435b40cf88c6048c231844d02c60662057c1bf03f9029e015827b00d702bc0c0402b80d600ac053867908a6116c2a185030a9a04dc0b5863f039a181a035c02b014e19e4229845b0a86140c08681ad046e09b407380cf000e01ac08d80da80d700ac05380cf0cf2114c22d89c9046e09b407385430a0604340d6800701ba152c097824d02fa100408d819100d6174a0bec6570b3e063c08d817c81bb111c31f811b0dd2079404586ee819f00ac053828d0cf20374229845b0a9a04dc00381a90bd6033c3a241a988a6116c2a5812f032e195c12a859e81bb114c22d85430a06153409b816a814f06a40158679014e08dc229826d057602fa053c02b01ba094433c81ef08a6116c2a5812f037609341fb80a70e8907be229845b0a86140c2f581c3827616520d4c1c3035200ac06e846308a6116c2a5812f07f2174c053871e838706a4015845308b6152c09780dd0386174c12a871e838700ac06e82b9071609320d4c0dd0056114c2e186e907f2095a06ec02b08a60a9c22d85430a9a140c09b80dd03de19e206ec2a700560af4229845b0a9a04dc4e481a9055e0fe4223808b0386037215ec02b00de007412642af8e3e0aae1c88712854f00ac2be845308b6152424881c50dd203bc146829982360bdc10981bf837e0022146c02b04a31bdc1fb8250838b0fe4212416388b6150c2978529073a058c15782d2829b0e1c12540898e6a0e142f2402b8056114c22d85410abe0222029c3f300a504e601c80c9043904461ed80c081bb101423e88f480d30fbc08c402b8056061c06e405f8532017a002c005096500ae015845308b603bc0348111023606b4153411187de1b9c4e4844701161baa034c0ef00d2046c0d680bf0cd20e34333406988a60fbc0c6824a8057114c22d85430a5e140c294814d0dc61bcc034839d02720b4c04282eb035a1b9c0158110829b053422983ef04960e04376414d88a60fc40a6824b070219a206ec3ef049902660b28443055607dc0e2809901b905ae15e816b039a0a3215ec1a90c0904ee0da810c82470a5c4e4844704a6098409d81230c020ad42c64123873a0fc40da8122857706b4073811a81e703cc07681d6856b0e2413042ad888e0ab408c813b056a065c129417d8cae05f432341118cd6044431e42af835a0bac01542538b42094c33042ab82ca07dc155421f855e172a089c44b0225023e1f7808e82f30e8c10f407187de01c2090c12102f108062948447032e0e7409c862f0c560bac228820084eb1b140cb863682830fdc1f786c4805709d40158140851b0a3431d414d852e150c2818529073a053409c42b98bb20e442f342a5854a174a15bc3810712177215ac597071218ca148c29100bd0a961c2838b0e31036e06d82a507161c7a158c0ef04190abe1c085cc82771afc1c485b2816302c409d416d887e05b40eb42a7817e19aa151c2a3054d05ce0b9861307121642156c2ad0c6a0fc431b42ad87ea0ffc36242a78b5a0e1c2d842a581b6179a072c28901c90a8e1c583850d550a861f783fb0c81087e179821e84c70bd41d082fd048106961c2838b0e2d0366220843504c606940814087831217e2008c23d053e001c06c81f3010e004214ec00b009d09060b281dc815b0904056428b87f2022a141c28b0506171a12cc25905370fdc0618679033e1832127c40b049d096614b854909220964010870a852b1c141c986fe84cb021c13242938712092a145c38507161bea141c3830b8909f62d583850d4509661fb83ef0e1507be12c811f81ce047a0a6c2eb013e053208fc11f03dd09d6144827c845310fc2218228816708dc0594009801209d2071c00901c5077600481dc83af00240eb4179801205e206fc00901bd02de00480b6834f00240d340d580120352016c009005905960048372819f063c1594091801202440f782c90282033c0b2416b88a605aa13ec4070122086a0ffc45b03fe093a13dc3ef04c109e620288f484e308dc138427788060bdc18641a5874a06941dc40dd8502037213ac37306f1023e227808e82e70e1c0b94273873609ea114c22907ad05d6224817484e3114c13641af87de))) (q (q (ReplayFast.packedGroup 6 0xd601a83ff03720814225803902b205440ab81c8807304d4281811d0a0a0554159403583720ffc22584e9026201941b6850902b20acc0a9811c805f1b641c986d4805301c438440218716100408a400d88160e7402f400b88c60082001c439080a002c04b83b700060cfc01a400388d6000c0648950800700bc001829d048e0032005c4050052002c10383b5041600e41a4400b88c200a402a846b087a10e4219843b080a01e409c803d043a002c017c339005d00f619f802e805310e402e846b04221014014821b0136011c19f80c9005d00a61088029131200d401cc043009d00d601c802e80530ed42358211066a101410c81cf069226b41908043019a01d406580a90052028c02c8355007a088c0398035013901f61fd81cd036213cc032820480f30eec234844480ef0fbc1fc86fc80e30e4c0384013835a004a038c70101f61c0a037c0f9029d01ae0d6806781fe000200bc1f7002d016e21f805b02c9018e03183a501a1018e0bc80e304ed017e121822f00e10146043818903661892015c29703f20a5c2a18503075619e4028802b02760fdc13083890c4101462da8679052e150c28181c28097065c0fd8678808b01141c083850b39011632683890b3500c61c885d6804f00140d680e0804b0b4c33c40238a86153428185a9026e009a00ec2890121005e1d480ae8027008c00080b1003a0a5c2a185290026009401881b505a6005a009c01d052e15242488021052e15240948543027a14a403b801304b100c638c80310c21001602283f704c200140b94045889a00040b8824b00020072012c2970a92124401086148047000414b8549092219e4028802080270ff4139838705de02141c78391066e052418e400584c2067c0b74001800a004c01283a104721014000828902720d7c23e802f04f1000600280010026009403c80230742016c11c82f5080a04141af804508d60dd40ee404580f2116409c809500aa012c0e8802f0089012e02a807908b20874119800b008b02ac0e5822903b9008e1d0823905ea016c23080d30045009605a8045052e150c28189c90049011605a8261000e031a01fc0ab039608a2012c44704c207b407a8025038e043a009c005007e11f4009840505120f6c05e4013800a00fc226845b0a86004c22380b5023201bc0c6829103d9004e0038013014e0bf417a8111011500fe22680dd007e0fbc157403f852e152424883f904c20e2c0968421081617b200bc3930e25001600b8005000200fc202822b00be0284022826701de066c158814b024900fe00b8001000e0a1c13380ef033605840b3814b0475008e0578262802f00140008017074202dc115823903a201142028285043601f41d0823908b2016c17a80d3034e0154082800b00d5005e0028001016e1014142822b01420f6c0e882fd012e030410d8435020201f403381d6800b000404c845900460a1c0028405042a017c02a8267002e03bc0cd80ad12120832002c023050e001401f80a108da018a01fc0010132008c003828701de066c0af8167007e0e840278263126602ba011c00101320e8405b8405050a085410e82390046074402582f501a6015422c80ab0396240c1eb40d388c207dc12040b7816a03c413040af847e092204cc099050e02bc202821500be02da057c0050132000400383db01a611b405080af050e052c0b440d381320a1c0028062813300040698405050a085404c80b681a7106405a800507b6098406d840b11c502f61dc843908e5026604c843507b6025a05bc3db01820402057c0d9077102660f981f7053e08f4081812280d7096c0ca825e800b099c000c001000a01ac130405f880a0a1c23088f5044a029c17a82fd011607dc10a825b024100060008453088e116c2a1810f00bd022e06a8165005a0ddc072405f82fe046202bc3ef01a5009604583870702190a000c00100ae02f411b845308b615242a0849109ee04342028025020a041c13c8225014e02640578109016e03a4125805f00dd02de1f782aa815f000405e8057021a1014082845308b6150427b8025020e08dc13c8225014e026405740a7847203cc0fe409984f20894202802505ea0bf41af80d5013203b41d983db088a0f2411680a706ca02dc06f40ed844a035404b81d701da0392086c45308b6272408f8447016a022c0a686430702092a057c0af0d9e017c38f408b8c9a022c32241078872000c11c8045001a274402740e980421b42069c3f90da102f6229867908b615242488230800b0fbc05e4001815e000400f83ef0d5d000605780e9080a001414280a105fa0254083812b01a6007c00083ef0df9000614b85430a0604342a48129080a0284175835f063e00040f188c9032a231a095c1af003d04261fc81e081a70a5c06985490bfa12440e240d3821205cc0bf80d2821302bc2fb40f7827e1a82074c0b501d2042407b411f88a609ac0e64109852e150c28181090256047c130412b8b3a18cc322838b01a5047e1518453023d04260d881cd0546006a07bc0f702de0982074c10902e6098206ec45b1392092c141812f054a037409580e8825f111c1c5828b03fe177c20485e08247099415440a587f60fe431c407980fa01e40528176821f043c0e9411f856a092c1c38598821f0e041c3861081130adc044410987f60fe42f84095812a0852078c0db01f6) (ReplayFast.packedGroup 5 0x1cf2007c67900c2000c0fd86248007001403082970a9212442a18503139209a42ed81df0e2a006423c800300aa039c023800f0e69000e002800100c20a5c2a481f30e72079c04781930005006614b85410abe11340f4873880071cdc0018734802f1894025867c800b018414b854304d200c4107839107de1ca2000c001000a1cfc35e8681030a1d0a002c0010d021af42f180050caa187c03e808101061c6c20182f7019e243c01d40058002001438d83f902f609a408b8491049e1d0a002c04f0002068c35e868101661d0a000c0010032005c2268005008e039c12583ef026609c435d4005800a06b412583f90cde02fc35540018032005c00d816f00020a8a00dc04701ce067413880d68033005c00c80010265006622685af0d6e18c41fd8292802f00ac00ac72507221cd2004c029001200a42318015018619e200ac029002a005c14a4015805204ac1d58463003204b438680010029006614b85490922002a00ac0030029002600482a104c1002600c82950052111c14b85430a06046403b804701ce002402c4019853600a200bc2170085005601c865c801306b40674001846e114c05f81ad000202ec08d4003800611841d08459047a111400a807b0012016a00ac017000604ac1d08067035a005400380f0802f000c23083a108b208f4222806708060bdc1b8846108b200ec02481c103b200fc0038092802b02d400d4009837a005a001c12b07420a5c2a1850300ce06b400a800302b2039c00482970a86140c0d6810b014a018a001c12b052e150c28183a100ce06b40858015000601fc2bc857300a61592001c3a100ce06f400a81ad02560a5c2a1850300b6006400182970a86140c08580c500ae006a00ac01504220e84033812b052e150c28181ad0216015c00f401987421164131806508890056035807f02560a5c2a185030742019c0d6806b05ee243c00a8065003200b401981d905ee100c22c890f007602341d080d106f210ec037836700da03f40ad406b82560a5c2a185030742019c0d6810b014a07b400d4065888608d4137837880c7031400d405f8e760884378405d80020064075806680ab0154099405982b206ba02ac9c5005d013e073804780fe0a62021c0430c1218341f980c30c1d010e30780430b1e0a5c4e484470c1a0fbc08a83850c15010e02382110085011e2f7860f07f6030c3064043852a183c14b85490922060c306403d8216044c0d6839900cd00e614a803d00720a5402186a907b60a5c1d085431392140c035856b0896056407382990c5a09f41224043842218b41fd86a901861a9a01ec56b00c600e63508039089603da01cc3870d49)) (q (ReplayFast.packedGroup 3 0xa5c2a484910002084400282310e31001603082970a92124412782d68007002c36e4001800a04cc0008003005e1bac2ed8023052e1cea001c0030bc6000c39d81330896000c00083890e860fbc02f4003852e27242a18001088e11f4001800f0022005c00d8187008a00d4044401b82ea0914327401180020a5c2a1847d0006111c008817500d21cf2008c1d501e1003e2d285dd032e009c0ea859a8007000423e846100060a0412e400385ca01343264001800209a403082970a8615044e4844d0a0614bc2af80050006003c2ed864d032e008439a871507f60bdc04f803d005e08f413f8011024e1ce200cc653032e) (q (ReplayFast.packedGroup 2 0x4003861c800b0184001844d0002002400280070cf206d4020814301ce0bac177801d0e31001e14b85430a520b4c0068012800b0a5c2a185290756014416980190049000e00a800300c20004002815d035a0172002c12b00c1000e00a8061052e152424889c9000a111c05c81150002001c001400580c2) (ReplayFast.packedGroup 0 0x1b80610006001400085f3032e17e2000c0610006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17976 : (runProg 6 (evenMask 217) (s17976,get4 s17976 0) p17976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h47 h52 h56 h63 h64 h76 h84 h87 h90 h106 h107 h108 h109 h110 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6408 u24 24),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1076,(R u62 Z2792 62),(R (R Z5095 u84 84) u112 112)⟩,⟨⟨Z247,(R Z7011 u40 40),Z247,Z247⟩,(R u126 Z1535 126),Z3318,(R (R (R Z5395 u90 90) u109 109) u124 124)⟩,⟨(R Z545 u107 107),Z1765,Z3611,(R (R (R Z5676 u100 100) u107 107) u117 117)⟩,⟨(R u71 Z736 71),(R u62 Z2351 62),(R (R Z4590 u107 107) u109 109),(R Z6060 u24 24)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6492,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1143 7),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R (R Z5174 u84 84) u112 112) u117 117)⟩,⟨⟨(R u7 Z316 7),Z7404,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1582,Z3373,(R Z5443 u100 100)⟩,⟨(R u108 (R u76 Z591 76) 108),Z1871,Z3733,(R (R Z5736 u112 112) u124 124)⟩,⟨(R u1 Z817 1),(R u121 Z2535 121),(R Z4937 u90 90),Z6148⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6580,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1277 121),(R u121 Z2962 121),(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u71 Z361 71),(R (R Z7526 u28 28) u40 40),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1646,Z3427,(R (R Z5490 u112 112) u117 117)⟩,⟨(R Z650 u109 109),Z1969,Z3858,(R (R Z5828 u109 109) u117 117)⟩,⟨(R (R Z911 u84 84) u90 90),Z2629,(R Z4984 u112 112),Z6240⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1390,(R u126 (R u121 Z3157 121) 126),(R (R Z5320 u90 90) u112 112)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1698 65),Z3519,(R (R Z5582 u117 117) u124 124)⟩,⟨(R Z701 u110 110),(R u71 Z2019 71),Z3881,Z5980⟩,⟨(R Z969 u87 87),Z2735,(R (R Z5032 u109 109) u117 117),(R Z6312 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6424,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1105,(R u56 Z2826 56),(R (R Z5127 u84 84) u100 100)⟩,⟨⟨Z270,(R (R Z7123 u24 24) u40 40),Z270,Z270⟩,(R u126 Z1546 126),Z3322,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨(R u108 (R u76 Z576 76) 108),Z1773,Z3617,(R (R (R Z5685 u100 100) u109 109) u124 124)⟩,⟨(R u71 Z748 71),(R u62 Z2364 62),(R (R Z4634 u109 109) u117 117),Z6076⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6508 u24 24),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1149 7),(R u57 Z2941 57),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R u71 Z320 71),Z7427,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1604 u87 87) u127 127),Z3382,(R (R Z5452 u100 100) u124 124)⟩,⟨Z605,Z1895,Z3776,(R (R (R Z5792 u107 107) u109 109) u117 117)⟩,⟨(R u65 Z849 65),(R u121 Z2548 121),(R (R Z4948 u90 90) u117 117),Z6180⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6612 u40 40),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1310 u28 28) u30 30),(R u62 (R u57 Z2970 57) 62),(R (R Z5277 u107 107) u109 109)⟩,⟨⟨(R u71 Z366 71),(R (R Z7592 u28 28) u40 40),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1653,Z3445,(R Z5517 u117 117)⟩,⟨Z654,(R Z1976 u110 110),Z3862,(R (R (R Z5848 u112 112) u117 117) u124 124)⟩,⟨Z922,Z2642,(R Z5003 u107 107),(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z6843 u28 28) u40 40),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1447,(R u126 Z3197 126),(R (R Z5344 u90 90) u109 109)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z7835 u40 40) u52 52),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u65 Z1704 65),Z3530,(R Z5604 u117 117)⟩,⟨Z705,(R (R Z2078 u100 100) u112 112),Z4319,Z5996⟩,⟨Z1027,(R Z2743 u61 61),(R (R Z5040 u112 112) u124 124),Z6328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6452 u24 24),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1121,(R u63 Z2836 63),(R (R Z5140 u84 84) u109 109)⟩,⟨⟨Z293,(R (R Z7165 u40 40) u52 52),Z293,Z293⟩,(R u63 Z1557 63),Z3335,(R Z5424 u112 112)⟩,⟨(R u76 Z580 76),(R (R Z1813 u100 100) u107 107),Z3642,(R (R Z5718 u107 107) u112 112)⟩,⟨(R Z779 u12 12),(R u63 (R u47 Z2407 47) 63),(R Z4910 u84 84),Z6104⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6532 u24 24),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1232 u87 87) u120 120),(R (R u57 Z2948 57) u61 61),(R Z5214 u109 109)⟩,⟨⟨(R u71 Z327 71),(R Z7446 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3388,(R (R Z5473 u107 107) u109 109)⟩,⟨Z620,(R (R Z1922 u109 109) u117 117),Z3805,(R (R (R Z5800 u107 107) u112 112) u124 124)⟩,⟨Z875,(R Z2586 u52 52),(R Z4959 u112 112),(R Z6196 u28 28)⟩⟩,⟨⟨⟨Z88,(R Z6648 u52 52),Z88,Z88⟩,Z1341,(R u57 Z3021 57),(R Z5287 u109 109)⟩,⟨⟨(R u71 Z370 71),(R Z7668 u40 40),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1657,Z3471,(R Z5538 u117 117)⟩,⟨Z663,(R u7 Z1993 7),Z3868,(R Z5934 u40 40)⟩,⟨Z940,Z2648,Z5007,Z6272⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6925,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1470 u30 30) u61 61),(R u126 Z3208 126),(R (R Z5366 u90 90) u112 112)⟩,⟨(R u106 (R u76 Z481 76) 106),(R Z1734 u42 42),Z3566,(R (R Z5630 u109 109) u124 124)⟩,⟨(R u47 (R u7 Z714 7) 47),(R u121 (R u106 Z2117 106) 121),(R Z4356 u117 117),(R Z6012 u40 40)⟩,⟨Z1046,(R u62 Z2777 62),(R Z5062 u84 84),(R Z6360 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6468,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1126,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R Z5165 u84 84) u109 109) u112 112)⟩,⟨⟨Z297,(R Z7273 u40 40),Z297,Z297⟩,(R u63 Z1566 63),Z3353,(R Z5435 u109 109)⟩,⟨(R u108 (R u76 Z587 76) 108),(R Z1817 u107 107),Z3656,(R (R Z5728 u109 109) u117 117)⟩,⟨(R u76 Z795 76),Z2507,Z4926,Z6124⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6552 u28 28) u40 40),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 Z1242 57),(R u121 Z2958 121),Z5224⟩,⟨⟨Z334,(R Z7463 u40 40),Z334,Z334⟩,Z1638,Z3418,(R Z5482 u109 109)⟩,⟨Z631,Z1951,Z3829,(R (R (R Z5819 u109 109) u112 112) u117 117)⟩,⟨Z882,(R Z2608 u122 122),(R Z4971 u109 109),Z6212⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6688 u40 40),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1373,(R u121 Z3059 121),(R (R Z5308 u117 117) u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z7718 u24 24) u40 40),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u1 Z1672 1),Z3501,(R (R Z5559 u109 109) u112 112)⟩,⟨Z680,(R u71 Z2007 71),Z3876,Z5964⟩,⟨Z958,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5025 u107 107) u117 117),Z6296⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6966 u40 40),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1496,(R u63 (R u47 Z3231 47) 63),(R (R (R Z5386 u90 90) u107 107) u117 117)⟩,⟨(R Z515 u12 12),(R u106 Z1756 106),Z3589,(R (R Z5648 u117 117) u124 124)⟩,⟨(R u7 Z722 7),(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z4408 u117 117),Z6040⟩,⟨(R (R Z1072 u87 87) u117 117),(R u62 (R u56 Z2786 56) 62),(R (R (R Z5080 u84 84) u90 90) u109 109),Z6376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6412 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1082,(R u126 Z2815 126),(R (R Z5107 u84 84) u109 109)⟩,⟨⟨Z267,(R Z7017 u40 40),Z267,Z267⟩,(R u126 Z1536 126),Z3319,(R (R (R Z5399 u90 90) u112 112) u117 117)⟩,⟨(R u76 Z573 76),Z1767,Z3614,(R (R (R Z5678 u100 100) u107 107) u124 124)⟩,⟨(R u71 Z739 71),(R u62 Z2356 62),(R Z4603 u107 107),(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z6496 u24 24) u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1145 7),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z5197 u90 90)⟩,⟨⟨(R u7 Z317 7),(R Z7406 u40 40),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1585,Z3375,(R (R Z5446 u100 100) u109 109)⟩,⟨(R u108 (R u76 Z592 76) 108),Z1879,Z3756,(R Z5739 u117 117)⟩,⟨(R u1 Z823 1),(R u121 Z2541 121),(R Z4941 u90 90),Z6168⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6584 u40 40),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1279 121),(R u121 Z2963 121),(R Z5260 u109 109)⟩,⟨⟨(R u71 Z362 71),(R Z7547 u40 40),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1649,Z3428,(R (R Z5492 u112 112) u124 124)⟩,⟨(R Z651 u109 109),(R Z1971 u110 110),Z3859,(R (R (R Z5833 u109 109) u117 117) u124 124)⟩,⟨(R (R Z914 u84 84) u90 90),Z2632,(R Z4987 u117 117),Z6244⟩⟩,⟨⟨⟨Z141,(R Z6788 u40 40),Z141,Z141⟩,Z1391,(R u62 Z3191 62),(R Z5321 u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R Z7768 u28 28) u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1700 65),Z3521,(R (R Z5591 u100 100) u112 112)⟩,⟨(R Z702 u110 110),(R u71 Z2022 71),Z3882,Z5984⟩,⟨Z973,Z2738,(R (R Z5034 u109 109) u124 124),Z6316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6428,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1108,(R u63 (R u56 Z2827 56) 63),(R (R (R Z5130 u84 84) u100 100) u109 109)⟩,⟨⟨Z287,(R (R Z7132 u28 28) u40 40),Z287,Z287⟩,Z1553,Z3324,Z5420⟩,⟨(R u76 Z577 76),Z1787,Z3619,(R (R Z5694 u100 100) u117 117)⟩,⟨(R Z754 u111 111),(R u62 Z2368 62),(R (R Z4636 u109 109) u117 117),Z6080⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6512 u24 24),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1222,(R u57 Z2945 57),Z5208⟩,⟨⟨(R u71 Z322 71),(R (R Z7434 u24 24) u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1605 u87 87) u127 127),Z3384,(R Z5456 u109 109)⟩,⟨Z606,Z1897,Z3780,(R (R (R Z5794 u107 107) u109 109) u124 124)⟩,⟨Z859,Z2560,(R Z4954 u100 100),Z6184⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6628,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1311 u28 28) u30 30),(R u62 (R u57 Z2972 57) 62),(R (R Z5278 u107 107) u112 112)⟩,⟨⟨(R u71 Z367 71),(R Z7607 u40 40),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1654,Z3446,(R (R Z5524 u100 100) u109 109)⟩,⟨Z656,Z1977,Z3863,Z5886⟩,⟨Z926,Z2644,(R Z5004 u109 109),Z6260⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6864 u40 40),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1461,(R u126 Z3199 126),(R (R Z5345 u90 90) u112 112)⟩,⟨(R u106 (R u76 Z470 76) 106),Z1712,Z3531,(R (R Z5625 u109 109) u112 112)⟩,⟨(R u7 Z707 7),(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z4324 u100 100),Z6000⟩,⟨Z1032,(R Z2744 u61 61),(R Z5043 u117 117),(R Z6332 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6456 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1123,Z2837,(R (R Z5141 u84 84) u112 112)⟩,⟨⟨Z294,Z7195,Z294,Z294⟩,Z1558,Z3341,Z5425⟩,⟨(R u108 (R u76 Z581 76) 108),(R Z1814 u100 100),Z3644,(R (R Z5721 u107 107) u117 117)⟩,⟨(R Z780 u12 12),(R u63 (R u47 Z2413 47) 63),(R (R Z4914 u84 84) u112 112),Z6108⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6536 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1233 u84 84) u87 87) u120 120),(R u121 Z2954 121),(R Z5215 u112 112)⟩,⟨⟨(R u71 Z329 71),(R (R Z7448 u28 28) u40 40),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3412,(R (R Z5474 u107 107) u112 112)⟩,⟨Z621,(R (R Z1923 u109 109) u117 117),Z3806,(R (R (R Z5812 u107 107) u117 117) u124 124)⟩,⟨Z877,Z2589,Z4960,Z6200⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6652,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1358,(R u57 Z3022 57),(R (R Z5288 u109 109) u117 117)⟩,⟨⟨Z387,(R (R (R Z7692 u24 24) u28 28) u40 40),Z387,Z387⟩,Z1658,Z3472,(R (R Z5551 u107 107) u109 109)⟩,⟨Z665,(R u47 (R u7 Z1995 7) 47),Z3873,Z5950⟩,⟨Z941,Z2649,(R Z5008 u117 117),(R Z6276 u40 40)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6939,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1472 u30 30) u61 61),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z5369 u90 90) u117 117)⟩,⟨(R u106 Z484 106),Z1744,Z3568,(R Z5632 u112 112)⟩,⟨(R u7 Z716 7),(R u121 (R u106 Z2119 106) 121),Z4380,Z6028⟩,⟨Z1047,(R u62 Z2780 62),(R (R Z5065 u84 84) u109 109),(R Z6364 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6472,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1127,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z5167 u84 84) u109 109)⟩,⟨⟨Z298,(R (R Z7285 u40 40) u52 52),Z298,Z298⟩,(R u63 Z1568 63),Z3355,(R Z5436 u112 112)⟩,⟨(R u108 (R u76 Z588 76) 108),Z1822,Z3663,(R (R Z5730 u109 109) u124 124)⟩,⟨(R u76 Z796 76),(R u57 Z2509 57),(R Z4929 u109 109),Z6136⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6568 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1248 57),(R u121 Z2959 121),(R Z5231 u117 117)⟩,⟨⟨(R u7 Z335 7),(R Z7472 u52 52),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1640,Z3422,(R (R Z5484 u109 109) u117 117)⟩,⟨Z646,Z1954,Z3830,(R (R (R Z5821 u109 109) u112 112) u124 124)⟩,⟨Z887,(R Z2611 u122 122),(R Z4972 u112 112),(R Z6216 u40 40)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6712 u52 52),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1375,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z5314 u90 90)⟩,⟨⟨(R u1 Z404 1),(R (R (R Z7725 u24 24) u40 40) u52 52),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u1 Z1677 1),Z3503,(R Z5561 u109 109)⟩,⟨Z683,(R u71 Z2010 71),Z3877,Z5968⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R Z5029 u109 109) u112 112),Z6300⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6982 u24 24) u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1497,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5390 u90 90) u109 109) u112 112)⟩,⟨(R Z518 u12 12),Z1757,Z3591,(R (R Z5655 u100 100) u109 109)⟩,⟨(R u47 (R u7 Z723 7) 47),(R u47 Z2207 47),(R Z4455 u117 117),Z6044⟩,⟨(R (R Z1073 u87 87) u117 117),(R u62 (R u56 Z2787 56) 62),(R (R (R Z5081 u84 84) u90 90) u112 112),Z6380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6416,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1102 u24 24) u30 30),(R u126 Z2816 126),(R (R Z5111 u84 84) u117 117)⟩,⟨⟨Z268,(R (R Z7029 u40 40) u52 52),Z268,Z268⟩,(R u126 Z1541 126),Z3320,(R (R (R Z5401 u90 90) u112 112) u124 124)⟩,⟨(R u76 Z574 76),Z1768,Z3615,(R (R Z5681 u100 100) u109 109)⟩,⟨(R u71 Z742 71),(R u62 Z2358 62),(R Z4632 u109 109),Z6068⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6500 u24 24),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1146 7),(R (R u56 (R (R (R Z2904 u24 24) u40 40) u52 52) 56) u64 64),(R (R Z5200 u90 90) u109 109)⟩,⟨⟨(R u71 Z318 71),Z7416,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1601 u87 87) u127 127),Z3376,(R (R Z5447 u100 100) u112 112)⟩,⟨(R u76 Z593 76),Z1888,Z3762,(R (R Z5790 u107 107) u109 109)⟩,⟨(R u65 Z840 65),(R u121 Z2542 121),(R (R Z4944 u90 90) u109 109),Z6172⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6596 u52 52),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1280 121),(R (R u121 Z2964 121) u122 122),(R Z5261 u112 112)⟩,⟨⟨(R u71 Z363 71),(R (R Z7559 u40 40) u52 52),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1650,Z3441,(R Z5495 u117 117)⟩,⟨Z652,(R Z1974 u110 110),Z3860,(R (R Z5839 u112 112) u117 117)⟩,⟨Z917,(R Z2634 u52 52),(R Z4991 u100 100),Z6248⟩⟩,⟨⟨⟨Z157,(R Z6813 u40 40),Z157,Z157⟩,Z1393,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5336 u90 90) u117 117)⟩,⟨⟨Z436,(R Z7777 u40 40),Z436,Z436⟩,(R u65 Z1701 65),Z3522,(R Z5600 u109 109)⟩,⟨(R Z703 u110 110),(R Z2024 u111 111),Z4068,(R Z5988 u24 24)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z2740 u61 61),(R Z5036 u112 112),Z6320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6432 u40 40),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1114,(R u56 Z2828 56),(R (R (R Z5134 u84 84) u100 100) u117 117)⟩,⟨⟨Z288,(R Z7150 u52 52),Z288,Z288⟩,Z1554,Z3326,(R Z5422 u107 107)⟩,⟨(R u76 Z578 76),Z1788,Z3620,(R (R Z5698 u100 100) u117 117)⟩,⟨Z758,(R u47 Z2402 47),(R Z4906 u84 84),(R Z6084 u40 40)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6516 u24 24) u40 40),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1229 u84 84) u87 87),(R u57 Z2946 57),(R Z5210 u100 100)⟩,⟨⟨(R u71 Z324 71),(R Z7437 u24 24),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1606,Z3385,(R Z5457 u112 112)⟩,⟨Z609,(R Z1919 u109 109),Z3789,(R (R Z5796 u107 107) u112 112)⟩,⟨Z864,(R Z2581 u52 52),Z4955,Z6188⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6632,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1312 u28 28),(R u63 (R u57 Z3019 57) 63),(R (R Z5285 u109 109) u112 112)⟩,⟨⟨(R u71 Z368 71),(R Z7613 u40 40),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1655,Z3469,(R Z5534 u109 109)⟩,⟨Z657,(R u7 Z1990 7),Z3864,(R Z5910 u24 24)⟩,⟨Z928,Z2646,(R Z5005 u112 112),Z6264⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6869 u40 40),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1464,(R u126 Z3201 126),(R (R Z5348 u90 90) u117 117)⟩,⟨(R u106 Z473 106),Z1713,Z3534,(R Z5626 u109 109)⟩,⟨(R u7 Z710 7),(R (R (R Z2082 u100 100) u112 112) u120 120),Z4328,Z6004⟩,⟨Z1038,Z2772,(R Z5047 u117 117),Z6348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6460,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1124,(R u63 Z2840 63),(R (R Z5144 u84 84) u117 117)⟩,⟨⟨Z295,(R (R Z7243 u24 24) u40 40),Z295,Z295⟩,(R u63 Z1560 63),Z3351,(R Z5427 u117 117)⟩,⟨(R u108 (R u76 Z582 76) 108),(R (R Z1815 u100 100) u107 107),Z3645,(R (R Z5725 u109 109) u112 112)⟩,⟨(R Z783 u12 12),(R u63 (R u47 Z2415 47) 63),(R (R Z4917 u84 84) u117 117),Z6112⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6544 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1235,(R u121 Z2955 121),Z5216⟩,⟨⟨(R u71 Z331 71),Z7454,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1634,Z3413,(R (R Z5477 u107 107) u117 117)⟩,⟨Z623,Z1924,Z3823,(R (R Z5817 u109 109) u112 112)⟩,⟨Z879,Z2602,(R Z4962 u117 117),Z6204⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6656 u40 40),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1363 u28 28),(R u63 (R u57 Z3029 57) 63),(R (R Z5290 u109 109) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z7707 u24 24) u40 40),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1659,Z3495,(R (R Z5552 u107 107) u112 112)⟩,⟨Z667,(R u7 Z1996 7),Z3874,Z5956⟩,⟨Z942,Z2658,(R Z5010 u124 124),(R Z6288 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6941 u40 40),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1487,(R u63 (R u47 Z3228 47) 63),(R (R (R Z5382 u90 90) u107 107) u109 109)⟩,⟨Z493,(R u106 Z1746 106),Z3570,(R (R Z5634 u112 112) u117 117)⟩,⟨(R u7 Z719 7),(R u108 (R u106 Z2164 106) 108),(R Z4392 u109 109),Z6032⟩,⟨Z1049,(R u62 Z2781 62),(R (R Z5066 u84 84) u112 112),Z6368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6476 u40 40),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z5168 u84 84) u109 109) u117 117)⟩,⟨⟨(R u7 Z309 7),Z7300,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1574,Z3357,Z5437⟩,⟨(R u76 Z589 76),(R (R (R Z1839 u40 40) u44 44) u52 52),Z3666,(R Z5732 u112 112)⟩,⟨Z811,(R u57 Z2512 57),(R Z4930 u112 112),Z6140⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6572,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1274 121),(R u121 Z2960 121),(R Z5240 u112 112)⟩,⟨⟨(R u7 Z336 7),(R (R Z7481 u40 40) u52 52),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1641,Z3424,(R (R Z5486 u109 109) u124 124)⟩,⟨(R Z647 u109 109),Z1957,Z3833,(R (R Z5824 u109 109) u117 117)⟩,⟨Z897,(R Z2612 u122 122),(R Z4975 u117 117),Z6232⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6726 u40 40),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1384,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5315 u90 90) u100 100)⟩,⟨⟨(R u1 Z405 1),(R (R Z7743 u28 28) u40 40),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u1 Z1678 1),Z3505,(R (R Z5562 u109 109) u117 117)⟩,⟨Z689,(R u71 Z2013 71),Z3879,Z5972⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z5030 u109 109),Z6304⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6991 u24 24),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1498,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z5391 u90 90) u109 109)⟩,⟨Z519,(R u106 Z1758 106),Z3609,(R (R Z5659 u100 100) u117 117)⟩,⟨(R u47 (R u7 Z725 7) 47),(R u47 Z2310 47),(R Z4456 u117 117),Z6052⟩,⟨(R Z1074 u117 117),(R u62 Z2789 62),(R Z5091 u84 84),Z6400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6420,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1103,(R u126 Z2818 126),(R (R Z5123 u84 84) u117 117)⟩,⟨⟨Z269,(R Z7120 u24 24),Z269,Z269⟩,(R u126 Z1542 126),Z3321,(R (R Z5404 u90 90) u117 117)⟩,⟨(R u76 Z575 76),Z1770,Z3616,(R (R (R Z5683 u100 100) u109 109) u117 117)⟩,⟨(R u71 Z745 71),(R u62 Z2362 62),(R (R Z4633 u109 109) u117 117),Z6072⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6504 u24 24),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1148 7),(R u57 Z2939 57),(R (R Z5201 u90 90) u112 112)⟩,⟨⟨(R u71 Z319 71),(R Z7418 u40 40),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1603 u87 87) u127 127),Z3378,(R (R Z5450 u100 100) u117 117)⟩,⟨Z599,Z1893,Z3763,(R (R Z5791 u107 107) u109 109)⟩,⟨(R u65 Z843 65),(R u121 Z2547 121),(R (R Z4945 u90 90) u112 112),Z6176⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6600,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1296,(R u62 (R u57 Z2966 57) 62),(R Z5264 u117 117)⟩,⟨⟨(R u71 Z364 71),(R (R Z7583 u24 24) u40 40),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1652,Z3443,(R Z5513 u109 109)⟩,⟨Z653,(R Z1975 u110 110),Z3861,(R (R Z5845 u112 112) u124 124)⟩,⟨Z919,Z2640,(R (R Z4994 u100 100) u109 109),(R Z6252 u24 24)⟩⟩,⟨⟨⟨Z160,(R (R Z6834 u24 24) u40 40),Z160,Z160⟩,(R u76 Z1426 76),(R u126 Z3195 126),(R (R Z5343 u90 90) u107 107)⟩,⟨⟨Z440,(R (R Z7810 u40 40) u52 52),Z440,Z440⟩,(R u65 Z1703 65),Z3524,(R Z5601 u112 112)⟩,⟨(R Z704 u110 110),(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z4092 u109 109),(R Z5992 u28 28)⟩,⟨Z1023,(R Z2741 u61 61),(R (R Z5038 u112 112) u117 117),Z6324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6448,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1118,(R u63 (R u56 Z2830 56) 63),(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨Z291,(R Z7153 u40 40),Z291,Z291⟩,Z1556,Z3333,(R Z5423 u109 109)⟩,⟨(R u108 (R u76 Z579 76) 108),Z1791,Z3632,(R (R Z5717 u107 107) u109 109)⟩,⟨Z774,(R u63 (R u47 Z2404 47) 63),(R (R Z4909 u84 84) u100 100),Z6100⟩⟩,⟨⟨⟨Z35,(R (R Z6528 u24 24) u52 52),Z35,Z35⟩,(R (R (R Z1231 u84 84) u87 87) u120 120),(R u57 Z2947 57),(R Z5213 u107 107)⟩,⟨⟨(R u71 Z326 71),(R (R Z7439 u24 24) u40 40),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3386,(R Z5460 u117 117)⟩,⟨Z618,(R (R Z1921 u109 109) u117 117),Z3803,(R (R (R Z5798 u107 107) u112 112) u117 117)⟩,⟨Z866,(R Z2582 u52 52),(R Z4958 u109 109),(R Z6192 u24 24)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6636 u40 40),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1314 u28 28) u30 30),(R u57 Z3020 57),(R Z5286 u109 109)⟩,⟨⟨(R u71 Z369 71),(R (R Z7625 u40 40) u52 52),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1656,Z3470,(R Z5535 u112 112)⟩,⟨Z661,(R u47 (R u7 Z1992 7) 47),Z3866,Z5918⟩,⟨Z938,Z2647,Z5006,Z6268⟩⟩,⟨⟨⟨Z194,(R (R Z6876 u40 40) u52 52),Z194,Z194⟩,(R (R Z1469 u30 30) u61 61),(R u126 Z3203 126),(R (R Z5365 u90 90) u109 109)⟩,⟨(R u106 (R u76 Z479 76) 106),Z1724,Z3564,(R (R Z5628 u109 109) u117 117)⟩,⟨(R u7 Z713 7),Z2083,(R Z4340 u109 109),Z6008⟩,⟨Z1044,(R u62 (R u56 Z2774 56) 62),(R (R Z5061 u84 84) u100 100),Z6352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6464,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1125,(R u63 Z2842 63),(R (R (R Z5161 u84 84) u107 107) u117 117)⟩,⟨⟨Z296,(R (R Z7252 u28 28) u40 40),Z296,Z296⟩,(R u63 Z1562 63),Z3352,Z5432⟩,⟨(R u76 Z586 76),(R (R Z1816 u100 100) u107 107),Z3647,(R Z5727 u109 109)⟩,⟨(R u76 Z790 76),(R (R (R Z2480 u40 40) u44 44) u64 64),Z4922,Z6120⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6548 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1239 57),(R u121 Z2956 121),(R Z5218 u117 117)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z7461,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,Z1637,Z3415,(R (R Z5481 u109 109) u112 112)⟩,⟨Z625,(R Z1945 u40 40),Z3827,(R (R Z5818 u109 109) u112 112)⟩,⟨Z881,(R Z2607 u122 122),Z4968,Z6208⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6672,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1372,(R u63 (R u57 Z3031 57) 63),(R (R Z5294 u112 112) u117 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z7713 u24 24) u40 40),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u1 Z1663 1),Z3498,(R (R Z5555 u107 107) u117 117)⟩,⟨Z670,(R u47 (R u7 Z1997 7) 47),Z3875,Z5960⟩,⟨Z943,Z2665,(R (R Z5021 u107 107) u109 109),Z6292⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6954 u40 40),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1495,(R u63 (R u47 Z3230 47) 63),(R (R (R Z5383 u90 90) u107 107) u112 112)⟩,⟨(R Z514 u12 12),(R u106 Z1755 106),Z3572,(R Z5639 u117 117)⟩,⟨(R u47 (R u7 Z720 7) 47),(R u108 (R u106 Z2177 106) 108),(R Z4407 u117 117),Z6036⟩,⟨Z1054,(R u62 (R u56 Z2783 56) 62),(R (R Z5077 u84 84) u90 90),Z6372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6488 u52 52),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1141 7),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z5170 u84 84) u109 109) u124 124)⟩,⟨⟨(R u7 Z314 7),(R Z7378 u40 40),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1580,Z3372,(R Z5439 u117 117)⟩,⟨(R u108 (R u76 Z590 76) 108),(R (R (R Z1844 u40 40) u44 44) u52 52),Z3672,(R (R Z5734 u112 112) u117 117)⟩,⟨(R u1 Z814 1),(R u57 Z2518 57),(R Z4933 u117 117),Z6144⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6576,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1276 121),(R u121 Z2961 121),(R Z5243 u117 117)⟩,⟨⟨(R u7 Z339 7),(R (R Z7517 u24 24) u40 40),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1643,Z3425,(R Z5488 u112 112)⟩,⟨(R Z649 u109 109),Z1963,Z3854,(R (R Z5826 u109 109) u124 124)⟩,⟨Z909,Z2613,(R Z4983 u109 109),Z6236⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6743 u40 40),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1389,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5319 u90 90) u109 109)⟩,⟨⟨(R u65 Z415 65),(R (R Z7749 u28 28) u40 40),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1692 65),Z3512,(R Z5577 u117 117)⟩,⟨(R Z700 u110 110),(R u71 Z2016 71),Z3880,Z5976⟩,⟨(R (R Z968 u84 84) u87 87),Z2729,(R Z5031 u109 109),(R Z6308 u24 24)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z6996 u28 28) u40 40),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u126 Z1530 126),Z3317,(R (R (R Z5393 u90 90) u109 109) u117 117)⟩,⟨(R u76 Z522 76),(R Z1761 u100 100),Z3610,(R (R Z5674 u100 100) u107 107)⟩,⟨(R u71 Z733 71),(R Z2320 u61 61),(R (R Z4486 u100 100) u112 112),Z6056⟩,⟨(R (R Z1075 u87 87) u117 117),(R u62 Z2790 62),(R (R Z5094 u84 84) u109 109),Z6404⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17976 ok17976)
