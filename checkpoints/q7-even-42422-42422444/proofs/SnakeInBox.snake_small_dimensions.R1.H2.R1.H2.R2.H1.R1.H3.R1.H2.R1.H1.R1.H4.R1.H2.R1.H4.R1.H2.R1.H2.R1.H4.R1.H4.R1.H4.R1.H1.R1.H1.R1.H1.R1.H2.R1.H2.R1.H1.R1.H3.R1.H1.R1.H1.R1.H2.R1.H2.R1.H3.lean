import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s21341 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 137999044608026) (lf 155653) (lf 155653)) (lf 7449468967) (lf 15906480301) (lf 1138808)) (node (node (lf 112710479126669) (lf 138001998348358) (lf 112710479126669) (lf 112710479126669)) (lf 11732412989545260630046) (lf 208915397509228) (lf 119852807815220)) (node (node (lf 85232590831888008332066826) (lf 127552476184584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 59928551710789) (lf 3391797) (lf 12885590080)) (node (lf 55528894341157) (lf 9224362949183415074970) (lf 3473785) (lf 1130517864806744072))) (node (node (node (lf 1204363) (lf 1130514568150859812) (lf 1204363) (lf 1204363)) (lf 3959873587) (lf 958563) (lf 837755300651417628)) (node (node (lf 1695883) (lf 138001997414468) (lf 1695883) (lf 1695883)) (lf 1153027620231151792) (lf 3195139) (lf 8053850164)) (node (node (lf 1946378253) (lf 891789696731480076) (lf 1946378253) (lf 1946378253)) (lf 6376005711) (lf 3547567) (lf 1026932872340865100)) (node (lf 126455045701766) (lf 15504023779) (lf 85771235524636) (lf 1130507969470382092))) (node (node (node (lf 9463472261) (lf 1130534359494672422) (lf 9463472261) (lf 9463472261)) (lf 105015777091751) (lf 2007219) (lf 7084387488397454164012)) (node (node (lf 14026940557) (lf 1130525565817438282) (lf 14026940557) (lf 14026940557)) (lf 1630279) (lf 3260685) (lf 918834387595395126)) (node (node (lf 6375596059) (lf 1044931881579446308) (lf 6375596059) (lf 6375596059)) (lf 16040714439) (lf 3539285) (lf 125358956118106)) (node (lf 102266125508746) (lf 65428391780423) (lf 9328820276) (lf 137998641954836))) (node (node (node (lf 79174032212100) (lf 134701986119728) (lf 79174032212100) (lf 79174032212100)) (lf 9224227824150619963546) (lf 8121147495) (lf 119858310889516)) (node (node (lf 85771907383428) (lf 74771354271752) (lf 85771907383428) (lf 85771907383428)) (lf 58829979623499) (lf 3195163) (lf 918836585679126586)) (node (node (lf 2886000675) (lf 127557308121156) (lf 2886000675) (lf 2886000675)) (lf 1728707) (lf 3408231) (lf 137999850315814)) (node (lf 103915460010125) (lf 61030076604459) (lf 12483387450) (lf 138001460477974)))) (node (node (node (node (lf 548883) (lf 1130525562596212762) (lf 548883) (lf 548883)) (lf 4362477613) (lf 61030076833871) (lf 774704904928591900)) (node (node (lf 6346382602072256233604) (lf 134705074077790) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105565935583390) (lf 2056381) (lf 112156629106740)) (node (node (lf 102815008792731) (lf 1044949471886704648) (lf 102815008792731) (lf 102815008792731)) (lf 12249124497688531386380) (lf 3522869) (lf 105561170198592)) (node (lf 125355869642914) (lf 14832738461) (lf 3219847) (lf 1103512759717183496))) (node (node (node (lf 1597603) (lf 1103512761596231716) (lf 1597603) (lf 1597603)) (lf 12550824099) (lf 974931) (lf 105563585773596)) (node (node (lf 927828394321723526) (lf 16443572292) (lf 927828394321723526) (lf 927828394321723526)) (lf 4765294659) (lf 3260675) (lf 868404)) (node (node (lf 990878240020267148) (lf 6125012668180596998164) (lf 990878240020267148) (lf 990878240020267148)) (lf 7449731147) (lf 3211591) (lf 112158239965260)) (node (lf 3288653833) (lf 15504007331) (lf 981870490002604060) (lf 1130517865075179532))) (node (node (node (lf 11074117765) (lf 1130507971483648042) (lf 11074117765) (lf 11074117765)) (lf 1107989974220161190) (lf 2056403) (lf 864785693569187884)) (node (node (lf 1204243) (lf 134705745363024) (lf 1204243) (lf 1204243)) (lf 12027736546106338197510) (lf 3244303) (lf 8486484158687564480566)) (node (node (lf 12819095707) (lf 936839987327434790) (lf 12819095707) (lf 12819095707)) (lf 53331750412361) (lf 3473755) (lf 14630600794)) (node (lf 26941055131685) (lf 135805726957799) (lf 837769595577647158) (lf 1130525562193559572))) (node (node (node (lf 352267) (lf 1130514568956166192) (lf 352267) (lf 352267)) (lf 12685107357) (lf 2023607) (lf 125355869110316)) (node (node (lf 10256632915856606773254) (lf 7674539163777948139528) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 99740291179273090748661770) (lf 3211553) (lf 12482936890)) (node (lf 11208532131) (lf 1531287650685304852) (lf 3211631) (lf 137997836271624)) (node (lf 8707655931444491223180) (lf 893035) (lf 112159515033676) (lf 138002668584982)))) (node (node (node (node (lf 1138821) (lf 1130496975964553252) (lf 1138821) (lf 1138821)) (lf 106114751766673) (lf 1958094) (lf 6863008536317934354460)) (node (node (lf 7527046286980775231620) (lf 138001460527166) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 4362592305) (lf 2007261) (lf 6443139124)) (node (node (lf 120409073885339) (lf 828743704692031500) (lf 120409073885339) (lf 120409073885339)) (lf 1062970472298815690) (lf 3244351) (lf 8053850184)) (node (lf 3691307043) (lf 14967070927) (lf 3441021) (lf 1130488178260787212))) (node (node (node (lf 1409359877) (lf 138001058676774) (lf 1409359877) (lf 1409359877)) (lf 11363716796102272647188) (lf 1007667) (lf 125354795368476)) (node (node (lf 139273) (lf 1103496271203270726) (lf 139273) (lf 139273)) (lf 14161633475) (lf 3482023) (lf 8486340043499488362550)) (node (node (lf 990895282651824268) (lf 936830091722784788) (lf 990895282651824268) (lf 990895282651824268)) (lf 14027448523) (lf 3195211) (lf 125351037239380)) (node (lf 58827831877675) (lf 13134604257418382426148) (lf 94567328546860) (lf 137998641578004))) (node (node (node (lf 188423) (lf 1130517867088445482) (lf 188423) (lf 188423)) (lf 34638576050203) (lf 1728691) (lf 918828887621337132)) (node (node (lf 10403094675) (lf 138004280361054) (lf 10403094675) (lf 10403094675)) (lf 40136939708425) (lf 3178773) (lf 125356540198966)) (node (node (lf 6510092317) (lf 936845484885573680) (lf 6510092317) (lf 6510092317)) (lf 6510223437) (lf 3318163) (lf 126459138850916)) (node (lf 26941055082509) (lf 131407143297191) (lf 100064887128118) (lf 137999044263958))) (node (node (node (lf 1400971) (lf 134705745100848) (lf 1400971) (lf 1400971)) (lf 1564735) (lf 25233924212) (lf 100060390408244)) (node (node (lf 12349243528) (lf 7305676339897124077576) (lf 12349243528) (lf 12349243528)) (lf 8043708269824413548682) (lf 3260711) (lf 12483035194)) (node (lf 12013854883) (lf 135254830104774) (lf 3482023) (lf 1130496974085505032)) (node (lf 3288719403) (lf 893029) (lf 1106016) (lf 138004682096662)))) (node (node (node (node (lf 1138823) (lf 138001058660388) (lf 1138823) (lf 1138823)) (lf 12886352016) (lf 202317522370640) (lf 100066027552796)) (node (node (lf 1187975) (lf 1130525565012131902) (lf 1187975) (lf 1187975)) (lf 106115557171377) (lf 1810621) (lf 1035947767908483124)) (node (node (lf 8043618171440365453450) (lf 6125012663782550487052) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1062970472298815628) (lf 3375425) (lf 112157300260940)) (node (lf 56628003266595) (lf 193520556818512) (lf 3383707) (lf 1103478675124649996))) (node (node (node (lf 2483134469) (lf 1130514568285077542) (lf 2483134469) (lf 2483134469)) (lf 34638307581975) (lf 111830139851395718072385586) (lf 94565113954348)) (node (node (lf 663569) (lf 138004280164422) (lf 663569) (lf 663569)) (lf 55530505183301) (lf 3260681) (lf 105565330604086)) (node (node (lf 516127) (lf 114354578554902) (lf 516127) (lf 516127)) (lf 13893198023) (lf 3391829) (lf 983124)) (node (lf 90068884532267570048622602) (lf 9003074085041039229092) (lf 981879286095626284) (lf 1130500273425743892))) (node (node (node (lf 1368199) (lf 134702523875376) (lf 1368199) (lf 1368199)) (lf 105015911211163) (lf 958565) (lf 94566053740588)) (node (node (lf 46732801122309) (lf 630578719186059272) (lf 46732801122309) (lf 46732801122309)) (lf 50033081294923) (lf 3277079) (lf 12214796342)) (node (node (lf 1335331) (lf 891817184522174526) (lf 1335331) (lf 1335331)) (lf 14027423888) (lf 3424613) (lf 15435907174)) (node (lf 97318390292645) (lf 1908966) (lf 1026922978950807610) (lf 134701985955862))) (node (node (node (lf 80999653353768227677749252) (lf 1130534360165761072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 34638576148527) (lf 1007675) (lf 100062001020980)) (node (node (lf 50031738724379) (lf 7674638242969750470664) (lf 50031738724379) (lf 50031738724379)) (lf 981897982089117834) (lf 3260715) (lf 126456320278586)) (node (lf 6778298403) (lf 12765696389844703002698) (lf 3375481) (lf 1130507969201946632)) (node (lf 3154468903) (lf 7315693613) (lf 868359) (lf 1130500273828397082))))) (node (node (node (node (node (lf 548869) (lf 1130512368456482842) (lf 548869) (lf 548869)) (lf 7449600047) (lf 1957999) (lf 774704901304713244)) (node (node (lf 95118293049477) (lf 138002266783818) (lf 95118293049477) (lf 95118293049477)) (lf 106115691405495) (lf 2105595) (lf 6443040820)) (node (node (lf 85232590957989897477251082) (lf 7674737322161552801800) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 42336231399437) (lf 3424565) (lf 981890278326222912)) (node (lf 125905692565667) (lf 9224371956382669815962) (lf 3506553) (lf 1130525561388253192))) (node (node (node (lf 1335435) (lf 1130517866685792292) (lf 1335435) (lf 1335435)) (lf 12550856883) (lf 958547) (lf 102265050841116)) (node (node (lf 1302663) (lf 134704133701700) (lf 1302663) (lf 1302663)) (lf 1153027620231119024) (lf 3219847) (lf 125352379449396)) (node (node (lf 1946329101) (lf 936825693676273676) (lf 1946329101) (lf 1946329101)) (lf 7449747535) (lf 3178821) (lf 125358016593996)) (node (lf 126456052375686) (lf 15369789635) (lf 819740903416971292) (lf 137998105083916))) (node (node (node (lf 10000343173) (lf 1130500274902138922) (lf 10000343173) (lf 10000343173)) (lf 9076653869361651925158) (lf 2056439) (lf 837764095804915756)) (node (node (lf 11879456905) (lf 138004280197194) (lf 11879456905) (lf 11879456905)) (lf 12027628456416746422278) (lf 3326221) (lf 112162400469046)) (node (node (lf 4228112407) (lf 7674737337554715590692) (lf 4228112407) (lf 4228112407)) (lf 16040845519) (lf 3359067) (lf 1035947768177016922)) (node (lf 837764100167843978) (lf 61029808136231) (lf 119856096297012) (lf 1130512368053829652))) (node (node (node (lf 1138699) (lf 138000521003056) (lf 1138699) (lf 1138699)) (lf 9224218816401005428890) (lf 8121147447) (lf 94565114314796)) (node (node (lf 10256632915856606773254) (lf 891787497707847688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 58829979639883) (lf 3244315) (lf 112162668904506)) (node (node (lf 3422871587) (lf 1071984268622544976) (lf 3422871587) (lf 3422871587)) (lf 1728659) (lf 3391851) (lf 138000521404464)) (node (lf 130303739076749) (lf 109412288176133265261609034) (lf 1105992) (lf 16844881942)))) (node (node (node (node (lf 548899) (lf 138004279803930) (lf 548899) (lf 548899)) (lf 401453) (lf 13503516619794991923246) (lf 774704905868115996)) (node (node (lf 7526974222789667537028) (lf 138003608961118) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 105565935550622) (lf 2105589) (lf 112157300195380)) (node (node (lf 120407194837147) (lf 8781587002582412951560) (lf 120407194837147) (lf 120407194837147)) (lf 12249124496039062568972) (lf 3359031) (lf 12885770304)) (node (lf 125355399856260) (lf 1826911) (lf 3375485) (lf 1130534357481406472))) (node (node (node (lf 7158066364012550996100) (lf 1130534359360454692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12550824083) (lf 974899) (lf 918820093004709916)) (node (node (lf 1140957193) (lf 134706147213380) (lf 1140957193) (lf 1140957193)) (lf 5033730115) (lf 3285391) (lf 983092)) (node (node (lf 990895282651873428) (lf 6272586620770541846548) (lf 990895282651873428) (lf 990895282651873428)) (lf 6375989319) (lf 3227975) (lf 13691076684)) (node (lf 3288637449) (lf 1876069) (lf 85770967449628) (lf 1130525561656688652))) (node (node (node (lf 11074183301) (lf 138000118349866) (lf 11074183301) (lf 11074183301)) (lf 12953526455) (lf 2056371) (lf 864785694508711980)) (node (node (lf 1543675923) (lf 1103512764549021776) (lf 1543675923) (lf 1543675923)) (lf 15503843527) (lf 3260687) (lf 981884781439172662)) (node (node (lf 14966579355) (lf 7674737338654227218470) (lf 14966579355) (lf 14966579355)) (lf 5436465225) (lf 3490139) (lf 14630715482)) (node (lf 26941055131661) (lf 131407277777095) (lf 918834388870463542) (lf 134705744871444))) (node (node (node (lf 614411) (lf 1103496269726875696) (lf 614411) (lf 614411)) (lf 12953559213) (lf 206716307161204) (lf 94566053920812)) (node (node (lf 12416360585) (lf 747672309497905160) (lf 12416360585) (lf 12416360585)) (lf 99740291233317385855918090) (lf 3244321) (lf 8486484160886587736122)) (node (lf 11476967587) (lf 1531287650685190164) (lf 3285391) (lf 1130488177992351752)) (node (lf 8707709976289488486540) (lf 7315742821) (lf 119856096428122) (lf 138003608223766)))) (node (node (node (node (lf 1204357) (lf 1103478676735262756) (lf 1204357) (lf 1204357)) (lf 105564995944592) (lf 16040902862) (lf 7527091322972686172188)) (node (node (lf 647215) (lf 1130512370872401982) (lf 647215) (lf 647215)) (lf 175926223028272) (lf 2007229) (lf 8053751860)) (node (node (lf 6862900449933387776138) (lf 7010429357724455305228) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 990906280989769868) (lf 3277119) (lf 868424)) (node (lf 3691372583) (lf 14967070879) (lf 3473789) (lf 1130493675819008012))) (node (node (node (lf 2483101701) (lf 1130507971215212582) (lf 2483101701) (lf 2483101701)) (lf 1387172460461588500) (lf 811091) (lf 10469851164)) (node (node (lf 3288473609) (lf 1130517868967493702) (lf 3288473609) (lf 3288473609)) (lf 15235375299) (lf 3514795) (lf 837769593363054646)) (node (node (lf 1302559) (lf 7674737328758622568468) (lf 1302559) (lf 1302559)) (lf 14027448519) (lf 3260747) (lf 125351439925332)) (node (lf 58827831894059) (lf 107598678076771388835266596) (lf 819749699509993516) (lf 1130488178797658132))) (node (node (node (lf 319495) (lf 1130525563669954602) (lf 319495) (lf 319495)) (lf 11585104751532957909034) (lf 9224480056518695862450) (lf 918828889097732140)) (node (node (lf 1220629) (lf 1130534363252768862) (lf 1220629) (lf 1220629)) (lf 44535120453641) (lf 3162391) (lf 1035927976967716918)) (node (node (lf 1297071879068286992) (lf 7674737344151785357360) (lf 1297071879068286992) (lf 1297071879068286992)) (lf 6510223433) (lf 3490145) (lf 125352379498596)) (node (lf 59926403915789) (lf 9076870068535266394278) (lf 12214951990) (lf 137999715434518))) (node (node (node (lf 1663115) (lf 127555160989744) (lf 1663115) (lf 1663115)) (lf 35738356244535) (lf 2056315) (lf 918834384642424884)) (node (node (lf 1269787) (lf 7674611221371986198536) (lf 1269787) (lf 1269787)) (lf 927853687049044106) (lf 3457321) (lf 1026922976736215098)) (node (lf 15235080355) (lf 1794139) (lf 3359091) (lf 1103478674856214536)) (node (lf 3288719399) (lf 893005) (lf 125351439925255) (lf 1130493676758532122)))) (node (node (node (node (lf 1204359) (lf 1130507971080994852) (lf 1204359) (lf 1204359)) (lf 1466419) (lf 202317522370608) (lf 7527109337371195686940)) (node (node (lf 1302673) (lf 138004280098878) (lf 1302673) (lf 1302673)) (lf 141300197695665) (lf 9445858999802391134396) (lf 119853881704500)) (node (node (lf 8043618172539877081226) (lf 6272586616372495335436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1695823) (lf 3408193) (lf 981896876067078220)) (node (lf 88859811120685952352403462) (lf 1859683) (lf 105562176487435) (lf 1130500272888872972))) (node (node (node (lf 4630618117) (lf 1130517866820010022) (lf 4630618117) (lf 4630618117)) (lf 65425170161687) (lf 2023669) (lf 94566053478444)) (node (node (lf 5436219409) (lf 1103512763877933126) (lf 5436219409) (lf 5436219409)) (lf 55531042054213) (lf 3178765) (lf 12214403126)) (node (node (lf 778271) (lf 936857579513495574) (lf 778271) (lf 778271)) (lf 14966972619) (lf 3424597) (lf 119853881753690)) (node (lf 90068884532267569981440010) (lf 1099008066820260004) (lf 94567328989228) (lf 134702523645972))) (node (node (node (lf 1630343) (lf 138001058758704) (lf 1630343) (lf 1630343)) (lf 102816351084699) (lf 958549) (lf 11543412780)) (node (node (lf 10182981046450943836164) (lf 7305541231908302716936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 58829174317131) (lf 3293463) (lf 8043645209526441345082)) (node (node (lf 2617548835) (lf 936853181466968126) (lf 2617548835) (lf 2617548835)) (lf 1728595) (lf 3457381) (lf 15436021862)) (node (lf 97318390292621) (lf 1908964) (lf 102263910383674) (lf 138000520839190))) (node (node (node (lf 81000833945388945089052676) (lf 138001461477438) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 96111964126363120197550110) (lf 2056411) (lf 100062672109620)) (node (node (lf 50031738740763) (lf 936849886690279432) (lf 50031738740763) (lf 50031738740763)) (lf 1679437) (lf 3457325) (lf 12483117114)) (node (lf 3557138469) (lf 12765696388194831515674) (lf 3408249) (lf 1130512367248523272)) (node (lf 4228243499) (lf 7315497005) (lf 1106026) (lf 101165405528090))))) (node (node (node (node (node (lf 548871) (lf 1130514567479771162) (lf 548871) (lf 548871)) (lf 1450033) (lf 7449960551) (lf 8043555121041219354652)) (node (node (lf 112710479093893) (lf 134704134553680) (lf 112710479093893) (lf 112710479093893)) (lf 106115691405471) (lf 2056429) (lf 8053653556)) (node (node (lf 85232590957989897410068490) (lf 1044943974328483848) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 44535388872717) (lf 3473717) (lf 119859653066816)) (node (lf 125905692565637) (lf 14832853197) (lf 3539321) (lf 134705744773128))) (node (node (node (lf 1335443) (lf 1130525563267301412) (lf 1335443) (lf 1335443)) (lf 12282388643) (lf 1007735) (lf 8043645193033766928412)) (node (node (lf 1695879) (lf 138002668585028) (lf 1695879) (lf 1695879)) (lf 1153027620096901296) (lf 3227907) (lf 15301640244)) (node (node (lf 86322065875085) (lf 7674737324360576057356) (lf 86322065875085) (lf 86322065875085)) (lf 5302214727) (lf 3227973) (lf 1035940071595622476)) (node (lf 3288653861) (lf 15369789603) (lf 837755301926486044) (lf 1130512367516958732))) (node (node (node (lf 11074084997) (lf 101166479269930) (lf 11074084997) (lf 11074084997)) (lf 1107989974287311026) (lf 2023651) (lf 837764096744439852)) (node (node (lf 14026940553) (lf 1130534361910591562) (lf 14026940553) (lf 14026940553)) (lf 98531217785703672605851654) (lf 3162383) (lf 100062672355382)) (node (node (lf 6375596055) (lf 828759099599880230) (lf 6375596055) (lf 6375596055)) (lf 8781650092566125297862) (lf 3391835) (lf 126458467762266)) (node (lf 102266058326154) (lf 13208400242012121219110) (lf 9329000500) (lf 1130514567077117972))) (node (node (node (lf 106507) (lf 1103490772168654896) (lf 106507) (lf 106507)) (lf 12953559227) (lf 7986798647) (lf 11543511084)) (node (node (lf 1252017190627065862) (lf 936823494652641288) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 58829979607107) (lf 3277083) (lf 102261695610938)) (node (lf 3422904355) (lf 14698569875) (lf 3441003) (lf 1130480481410842632)) (node (lf 6936768500368374268044) (lf 109412288167125515646877738) (lf 112159514853452) (lf 138001997414422)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130534358689366042) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4362477613) (lf 16040902862) (lf 94568469331996)) (node (node (lf 7527046280383705464964) (lf 16443572408) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 105015844192414) (lf 2105533) (lf 112158239719476)) (node (node (lf 102814874558611) (lf 666609712141336588) (lf 102814874558611) (lf 102814874558611)) (lf 12249124497688531337228) (lf 3359035) (lf 12885884992)) (node (lf 125355869642884) (lf 12913153249393756454942) (lf 3391869) (lf 1130484879725854732))) (node (node (node (lf 1089541) (lf 1130496976098770982) (lf 1089541) (lf 1089541)) (lf 1387172460461703204) (lf 1007715) (lf 981870487788011548)) (node (node (lf 139277) (lf 138004682096708) (lf 139277) (lf 139277)) (lf 5033746499) (lf 3350935) (lf 7527109351664846848054)) (node (node (lf 990895282651873420) (lf 828747003763834900) (lf 990895282651873420) (lf 990895282651873420)) (lf 7449731143) (lf 3260743) (lf 13691191372)) (node (lf 162730942447652) (lf 59930162274341) (lf 85771235967004) (lf 1103512759985618956))) (node (node (node (lf 1105927) (lf 1130512369530224682) (lf 1105927) (lf 1105927)) (lf 12886417590) (lf 1859795) (lf 105564659515436)) (node (node (lf 1812111379) (lf 1130534362313244752) (lf 1812111379) (lf 1812111379)) (lf 1035941177349128326) (lf 3293455) (lf 119858981978166)) (node (node (lf 14966841503) (lf 855785096081817648) (lf 14966841503) (lf 14966841503)) (lf 53331750395977) (lf 3211615) (lf 868448)) (node (lf 24741897609229) (lf 131407277777063) (lf 100064886947894) (lf 138004279754772))) (node (node (node (lf 1155211) (lf 1130517867491098672) (lf 1155211) (lf 1155211)) (lf 12953559197) (lf 206716307161204) (lf 11543593004)) (node (node (lf 1515669) (lf 7305658325498614562824) (lf 1515669) (lf 1515669)) (lf 99740291233317385788735498) (lf 3277089) (lf 981886980462428218)) (node (lf 12013838499) (lf 1827027) (lf 3441009) (lf 1130493675550572552)) (node (lf 8707709974640019669132) (lf 7315742797) (lf 14630838362) (lf 16443572246)))) (node (node (node (node (lf 1335429) (lf 1130500274499485732) (lf 1335429) (lf 1335429)) (lf 12886352044) (lf 16040902862) (lf 8043600157037493141532)) (node (node (lf 81605370723245044590002182) (lf 1130514569895690302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 106115691389105) (lf 1941725) (lf 688180)) (node (node (lf 8043492070650799079562) (lf 7453151215494289850380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8707854109071898132620) (lf 3309887) (lf 983112)) (node (lf 6912663591) (lf 122610177917086) (lf 3506557) (lf 1130494775330652172))) (node (node (node (lf 4630585349) (lf 137999849914406) (lf 4630585349) (lf 4630585349)) (lf 1499191) (lf 811059) (lf 10469965852)) (node (node (lf 5435957257) (lf 1130525565549002822) (lf 5435957257) (lf 5435957257)) (lf 46734412128323) (lf 3383707) (lf 837769594302578742)) (node (node (lf 253979) (lf 101166881308694) (lf 253979) (lf 253979)) (lf 14966989007) (lf 3457357) (lf 15301640276)) (node (lf 90067113590792198824411146) (lf 128108474425509) (lf 837764098019508268) (lf 1130494775867523092))) (node (node (node (lf 581639) (lf 138004279935018) (lf 581639) (lf 581639)) (lf 11585104751532957909018) (lf 2007157) (lf 918828890037256236)) (node (node (lf 46732801122323) (lf 134706148212846) (lf 46732801122323) (lf 46732801122323)) (lf 44535120437257) (lf 3211543) (lf 126456051843126)) (node (node (lf 1297089471254331408) (lf 114361557975108) (lf 1297089471254331408) (lf 1297089471254331408)) (lf 14027440332) (lf 3514795) (lf 15301689444)) (node (lf 11068532859376786292772) (lf 9076870067985174806694) (lf 918836587893719098) (lf 137999849668630))) (node (node (node (lf 1155085) (lf 138004279984176) (lf 1155085) (lf 1155085)) (lf 35738356244527) (lf 1007723) (lf 100061195714612)) (node (node (lf 32437539397651) (lf 792708305771692040) (lf 32437539397651) (lf 32437539397651)) (lf 981897982156300426) (lf 3195179) (lf 125356808634426)) (node (lf 8338730055520019054755) (lf 52232909840411) (lf 3391859) (lf 1130500272620437512)) (node (lf 4228259887) (lf 892973) (lf 125351439925259) (lf 1130494776270176282)))) (node (node (node (node (lf 1335431) (lf 137999715696676) (lf 1335431) (lf 1335431)) (lf 3691421747) (lf 1657385143260282928) (lf 8043618171436002656284)) (node (node (lf 1695889) (lf 1130534361105285182) (lf 1695889) (lf 1695889)) (lf 869299194305118384) (lf 2105536) (lf 119854821228596)) (node (node (lf 1286173) (lf 7010456379322219577356) (lf 1286173) (lf 1286173)) (lf 5436465227) (lf 3440961) (lf 1026932871938179148)) (node (lf 127005875298467) (lf 7181475939) (lf 9060483083) (lf 134702523580428))) (node (node (node (lf 4630683653) (lf 1130525563401519142) (lf 4630683653) (lf 4630683653)) (lf 11437512784544503578662) (lf 2056437) (lf 11543150636)) (node (node (lf 9731940489) (lf 1130534361642156102) (lf 9731940489) (lf 9731940489)) (lf 55531042086981) (lf 3195149) (lf 8486421108292781178934)) (node (node (lf 2080595991) (lf 891797393312874522) (lf 2080595991) (lf 2080595991)) (lf 16040714443) (lf 3473749) (lf 14630518874)) (node (lf 102815948431523) (lf 1099008067021611172) (lf 102263909990452) (lf 138001058529300))) (node (node (node (lf 1122313) (lf 1103486374122078256) (lf 1122313) (lf 1122313)) (lf 9224227824150620029098) (lf 958517) (lf 8486484153190006341676)) (node (node (lf 10537312403) (lf 7674476113383164837896) (lf 10537312403) (lf 10537312403)) (lf 50032947060803) (lf 3326231) (lf 864793390150582330)) (node (node (lf 2885984291) (lf 7674737351848366751806) (lf 2885984291) (lf 2885984291)) (lf 6107603027) (lf 3506533) (lf 983146)) (node (lf 95119232770189) (lf 61030211084363) (lf 102263910498362) (lf 12349038614))) (node (node (node (lf 81000834017446539126980612) (lf 16443179076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11732417495893935505438) (lf 2056379) (lf 12214255668)) (node (node (lf 50031738707987) (lf 7674701293364533772296) (lf 50031738707987) (lf 50031738707987)) (lf 44535388921925) (lf 3522861) (lf 12483231802)) (node (lf 6778363941) (lf 9224371956933029675162) (lf 3424633) (lf 1130514566271811592)) (node (lf 7449468971) (lf 15906676941) (lf 868363) (lf 138001058578458))))) (node (node (node (node (node (lf 286739) (lf 1130517866014703642) (lf 286739) (lf 286739)) (lf 4362477615) (lf 7449960527) (lf 8412490002516081475612)) (node (node (lf 112711552966797) (lf 138002669437008) (lf 112711552966797) (lf 112711552966797)) (lf 105565935583414) (lf 2056413) (lf 981896874993221684)) (node (node (lf 87421711769747) (lf 8191291192222633558024) (lf 87421711769747) (lf 87421711769747)) (lf 12249124497688531386436) (lf 3506485) (lf 125357211287616)) (node (lf 94569074278532) (lf 14832853149) (lf 3187075) (lf 138004279656456))) (node (node (node (lf 1597587) (lf 134705745002532) (lf 1597587) (lf 1597587)) (lf 12282388627) (lf 974947) (lf 864776897476165660)) (node (node (lf 1695903) (lf 138003608223812) (lf 1695903) (lf 1695903)) (lf 1597507) (lf 3252619) (lf 8053932084)) (node (node (lf 846763051944411276) (lf 693635708220522516) (lf 846763051944411276) (lf 846763051944411276)) (lf 6375989323) (lf 3162439) (lf 126457528238156)) (node (lf 2617548809) (lf 15504007363) (lf 85770967351324) (lf 1130514566540247052))) (node (node (node (lf 10000375941) (lf 138001058709546) (lf 10000375941) (lf 10000375941)) (lf 1107986675685277862) (lf 2056419) (lf 8412580083304722071596)) (node (node (lf 14027202705) (lf 1130525566220091472) (lf 14027202705) (lf 14027202705)) (lf 12027736546106405347334) (lf 3211535) (lf 12214501430)) (node (node (lf 6375858207) (lf 891803990382641190) (lf 6375858207) (lf 6375858207)) (lf 1712209) (lf 3440987) (lf 119854821359706)) (node (lf 1417261) (lf 131407277777123) (lf 837769590141796359) (lf 1130517865612050452))) (node (node (node (lf 221195) (lf 1130512369932877872) (lf 221195) (lf 221195)) (lf 12685107373) (lf 2023655) (lf 1026915281094344748)) (node (node (lf 1252030385236402182) (lf 7305604282303086018568) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 99739700883462732043010058) (lf 3178785) (lf 102262635135034)) (node (lf 6644129827) (lf 1531287650685304900) (lf 3457387) (lf 1130484879457419272)) (node (lf 8707709976289488486564) (lf 1941613) (lf 981896878281670732) (lf 138002265882646)))) (node (node (node (node (lf 1106053) (lf 1130494776941264932) (lf 1106053) (lf 1106053)) (lf 532529) (lf 1958118) (lf 1026906483658752028)) (node (node (lf 7527046286980976582794) (lf 138004682702958) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1581121) (lf 2007277) (lf 13690830900)) (node (node (lf 120407060603027) (lf 6272559594774731063308) (lf 120407060603027) (lf 120407060603027)) (lf 114912724082829) (lf 3391803) (lf 112158239719496)) (node (lf 1368103) (lf 1576312102422429726) (lf 3416479) (lf 137998104707084))) (node (node (node (lf 872488965) (lf 1130500274633703462) (lf 872488965) (lf 872488965)) (lf 1387172460461703188) (lf 1007699) (lf 119857237147676)) (node (node (lf 5435957261) (lf 1130514570432561222) (lf 5435957261) (lf 5435957261)) (lf 13624729795) (lf 3449251) (lf 8043618185729653817398)) (node (node (lf 8117414155484147122316) (lf 7010456383720266088468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7449862223) (lf 3342663) (lf 14630469716)) (node (lf 1400875) (lf 13134604257418382426180) (lf 85770967646236) (lf 1130534357749841932))) (node (node (node (lf 73735) (lf 1130514568553513002) (lf 73735) (lf 73735)) (lf 1531963) (lf 1859763) (lf 11543314476)) (node (node (lf 1812127763) (lf 134705745477726) (lf 1812127763) (lf 1812127763)) (lf 44535120453701) (lf 3326223) (lf 1026920778652483638)) (node (node (lf 122058542669978) (lf 891809487940780080) (lf 122058542669978) (lf 122058542669978)) (lf 5436448841) (lf 3277151) (lf 983136)) (node (lf 59926403964965) (lf 128108608413863) (lf 981884783653765174) (lf 1130534358286712852))) (node (node (node (lf 1269899) (lf 1130525564072607792) (lf 1269899) (lf 1269899)) (lf 12684992669) (lf 206716307161204) (lf 11543707692)) (node (node (lf 1515657) (lf 7674593206973476683784) (lf 1515657) (lf 1515657)) (lf 120410282221763) (lf 3227943) (lf 119859250413626)) (node (lf 11476983971) (lf 1827015) (lf 3457393) (lf 1130494775062216712)) (node (lf 8707709976289488437388) (lf 7315742765) (lf 14630871130) (lf 16846225430)))) (node (node (node (node (lf 1597573) (lf 134702523777060) (lf 1597573) (lf 1597573)) (lf 11879678096) (lf 7449747505) (lf 819740901202378780)) (node (node (lf 1187979) (lf 1130517868430622782) (lf 1187979) (lf 1187979)) (lf 141300197744825) (lf 1941693) (lf 119853210615860)) (node (node (lf 8043618172539944263818) (lf 693631310174011404) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1062970472097464460) (lf 3350935) (lf 112156629172300)) (node (lf 30239724199971) (lf 6510338129) (lf 3539325) (lf 1130496974353940492))) (node (node (node (lf 1409392645) (lf 1130512369261789222) (lf 1409392645) (lf 1409392645)) (lf 34638307680279) (lf 679987) (lf 918828887084269612)) (node (node (lf 401425) (lf 134705745281094) (lf 401425) (lf 401425)) (lf 46734412161093) (lf 3178761) (lf 102266795671606)) (node (node (lf 253975) (lf 108856349327382) (lf 253975) (lf 253975)) (lf 16040730831) (lf 3490125) (lf 868436)) (node (lf 90068884478223274941366282) (lf 1099008067021611234) (lf 94567328809004) (lf 1130496974890811412))) (node (node (node (lf 1122439) (lf 1130534359763107882) (lf 1122439) (lf 1122439)) (lf 11585104749883086422042) (lf 991349) (lf 94565114216492)) (node (node (lf 46732801187861) (lf 138004683096174) (lf 46732801187861) (lf 46732801187861)) (lf 1663051) (lf 3227927) (lf 12214681654)) (node (node (lf 1297089473536049168) (lf 936857586492899398) (lf 1297089473536049168) (lf 1297089473536049168)) (lf 14027440272) (lf 3391845) (lf 15301804132)) (node (lf 11068532859376786243596) (lf 15638249700) (lf 981886982677020730) (lf 138000118136854))) (node (node (node (lf 24740152582149) (lf 1103512762401538096) (lf 24740152582149) (lf 24740152582149)) (lf 35738356211759) (lf 1007707) (lf 981884780365135924)) (node (node (lf 50029725442067) (lf 7305703361494888349704) (lf 50029725442067) (lf 50029725442067)) (lf 981896882577490058) (lf 3244331) (lf 1035930175990972474)) (node (lf 1351717) (lf 50033349713947) (lf 3252619) (lf 138001058430984)) (node (lf 7449485359) (lf 7315693645) (lf 15435874315) (lf 1130496975293464602)))) (node (node (node (node (lf 1597575) (lf 1130512369127571492) (lf 1597575) (lf 1597575)) (lf 3959857203) (lf 202317387923504) (lf 837755299711893532)) (node (node (lf 1302667) (lf 134703462531140) (lf 1302667) (lf 1302667)) (lf 1153027620231151800) (lf 3187075) (lf 14630469684)) (node (node (lf 1946378261) (lf 828755799320117260) (lf 1946378261) (lf 1946378261)) (lf 5436465223) (lf 3522881) (lf 112158239883340)) (node (lf 100066766635142) (lf 7181492323) (lf 774704907143184412) (lf 138001058463756))) (node (node (node (lf 4630814725) (lf 134705745018918) (lf 4630814725) (lf 4630814725)) (lf 105015777091763) (lf 2007267) (lf 100067101294636)) (node (node (lf 11879456909) (lf 1130517869235929162) (lf 11879456909) (lf 11879456909)) (lf 97926681079912863791333380) (lf 3244301) (lf 918834386655871030)) (node (node (lf 4228112411) (lf 936833390257668122) (lf 4228112411) (lf 4228112411)) (lf 14966972615) (lf 3490133) (lf 1026940568922259546)) (node (lf 94569476931722) (lf 1892455) (lf 112159514787892) (lf 1130507970007253012))) (node (node (node (lf 9740205138888510980100) (lf 1130507971886301232) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9224227824150620029082) (lf 2007269) (lf 981879283881033772)) (node (node (lf 10537312389) (lf 7674512142180183867400) (lf 10537312389) (lf 10537312389)) (lf 58829040083011) (lf 3162395) (lf 105565599039546)) (node (node (lf 6644080675) (lf 936859778536783940) (lf 6644080675) (lf 6644080675)) (lf 1794259) (lf 3539301) (lf 134701181263908)) (node (lf 97318390243469) (lf 61030076801099) (lf 12483354682) (lf 16845832214))) (node (node (node (lf 95118293082253) (lf 134703463465030) (lf 95118293082253) (lf 95118293082253)) (lf 11732417495893667069982) (lf 1007725) (lf 12482723892)) (node (node (lf 85231410240267290920763402) (lf 936823494653018120) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 44535388921869) (lf 3375413) (lf 105560230494272)) (node (lf 6778429477) (lf 9224371956933029609626) (lf 3449251) (lf 1103496267042521096)) (node (lf 4228243495) (lf 15906676909) (lf 983051) (lf 1130507970409906202))))))
set_option maxRecDepth 524288 in
private def p21341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x274e0298055106d271e1e189c0934f01b423d89a693830ab416449a9932e223e01281c490b711ec194832d0adb21a44c488668947262445a4005800a271c4d481b30946211c0d9800509461224241847d00d215b41528287051208d4099814d0292270232fc80313122012302c04512f915b60d9800510b6128e4e389a900b21224243847d08f60904146819f013e029c099814d029200a40ac8169025a0be42b684a30ff21e6c40a884310de21a40908375039a1812251c051115a197c44784a30392072c3c9488f83ee20144e988c08cbf1224243812d08f61e5c40887f7109e214c0e8812106ea18122b6c09f1352197c3eb400580b200140b4888f03661224241847d0ada04cc0a68149054a0a1c11a89e093cb277c04a49e38aee135a4f0c06d083222b442d89c183ee1f7c3fe8051019e02dc07189c113bf135c2bb84c88adb1224241847d0ad9277604a84c913b7129c26b80e893ab105c40349d187c21f9a456c06700d21fda002c489090611f400289d089571fe409e87da800b0014036841900b206cc04d8133029a0524255806903fa27540cf8241139222b24ecc17f0c79275640a87d30fe620944e9c0b7065e26f602889bc9347268c25b49c18fbe222c028832f0129223e120819e895701640cf8241108d0016244848500da10640f381b3090e11ec00a8025005226b44e9809b014e04cc0a6808d01120be409582fb023a12ac01289ad02b201a40fe888f00a200144ea87f910de21a4067832f06ea0f8417589c10201275e2b584e493ab06ac0e484a3110603ac3be44a383fa01a419483e1036e13d425184c7016e0252002c8150fe6209441080cf016e00124e9c489090611f44e8c289051a090415248ad90b606ac3bb488f8912121420c81e708fa197c14682410fbd197e01289ad005211ec053814d05f21f6c3e987d10fce1fac0e483e106ea197a255c4ab0fad207640e876d05a2207a255c8430fee214c42780b703ee019c0678005865e0dd4002441988fa22b20d9c489090a11f420c81b300da12ac4cd888f03ce22b60b781c4911f266c4e6888e807f0574034830f115a231401f82ab0019273e1478152939b11f414a8241050d266e255882b0366266c42081a70f16272e02b89c9808201824d5c47d0896110c4d2c28d05120a5412344ab836610640ee81df10ae21e403481f1095604cc0a6814911a61fc4406899f00a202dc4de44df851e08d4143449f893e134c07244ab836610640ef8489090611f4146828904960a920d9c1b3013e26aa0d9c7af015a0194244848709be215c25589ab014605340a488d30fe220340968121019e01444cf89a5137202540fc8841033e08d407184d50946138407f81b30c6526ae20c89c708fa26aa255c419138e11f425589ab93560a22255c7af083200944d6880d0242137c42b8489090a07b40b4884103f2014c01480ad134a019423d80a7029a0be446987f1118a267c06783750955137e3d78419138e02b44d28065038e11f423d81d9038a20ac0128029007226b4406812100f212ec24f84df13920a24053814d05f2234c3f888c5019e0dd408049c9883226ac4e3c489090a11f40f581ef136701c44d9499b88321224242847d012e026c1448211133607ac4e2c1ef136705ac0e2499b883211f404d8289042221e44cd8489090602f415289b30f15270e2c385268a67129c29582c28957040404a84e10b12131a002c10109c2139425184ab098e14cc04a800505cd106620c888e938313942b585329373033c02889b8937f11f414480a9051e0c6c4dac153012a268c27349af88fa11ec03781168f9f1f3c090806d0f5d106623e841910f20a54144809b042510664d488570832072441581cb0f5e26bc3c5804f016e26940f88069136a05340a488d30fe220344cf89bd819e26ee04a89b9899226de25384d701c926d623e828d136709044d8c1a9108126be024806d0912121c05e818701120094075812b135b05244cb49ab852a223a4d4c47d00e207024d3c30f05e9158e4c48370831b163c2b14189831200540c649a5826e1fc24d1c58709891f3e08e811f02421f3c3d789a1808e02224cfc47b06560c9c4cec8bd131223124cdc47d01360a32332c0590c9f05a40cf4419883219ba2b7c41b096312c42b7456d854a0a2220cc66d07d2193c3328353083215b4257c4af0afa25aa4ccc029030d162e2c58480932f11f423d899180de046a25ac2550a1a12d42bc846c82e72644286417182e205cc229435984da0d62259c4b30b052656230846a932715ec280c58f0a0114762be84af0a3a0a4a28cc4b50a31142e2cc850a9323166427f497f845e140e240897f0a0514ee2bf853a8a8716642a1498f88fa097c1308229037d26362bf850286b30e24040812c86ab0d5404e835882db05b40b589869317261c038816b037d26260398339055e0be2131c47d04ce098a4c3c47d04c526162b584d893070284052802a930312042ac897f8afe16424bec05700c125ee23e86fa92f31df41ba878292ef1204149858d0b1e146a4bac38904de126a4b9c38909350de623b82e107da0de4240854312e316642c5496f88ae11b41d8857b0aaf163c2ab496d88ee0b841bd496b88ae11c2237c45708c611ba4b4c479044209cc129496787e60c1a4b2c20d07ea0752235c45708d51c7e1a783530e3d) (ReplayFast.packedGroup 6 0x273c528440983f2058403484cb09e202540cd83bf081210544cf88d2950b033c09e806904a208e407f85991507278c27149b3947e1b7240ac47d102a26cc42144cd84fe144428a85770aa213bc266819b012a0efc1978415133d29fe53f880c94bb05ac52e4a8185f2208253fc25110ad29f617c88688a4b15dc29245178a2e14ba53dc0bf14f220b40fd8833052a086253cc06d08fa076c0e04a778636282c53ac411108129ce4f8809494e305ac0c34a6f898e0252536c0cb0fa929ae421825110bd299e038841894cb047409082790f3d297623e807103b2070a529c11d02a5288612880fe8b33033c071450d80d206d208bc06f0912121c23d847d0426026c05f811708e3265c068813082e711cc009840b00ba289423e86fb04961c2c35481730896110c5108249031e087c22e829114ce11cc009840b00ba289423e86fb04961aa43ae821f091212140bb817b0cda11c42cc850d04ae06bc521c1e70a3307b405f821888e311742bc847082e7087c0b9825503561462510c14914412896225844301e228941224a2994521052287c58f0a1d27fe02780b1026e054c07189f793c613aa4bdc56b09f117ee04d82188987145c261440b88161ecc07687fc896b1fcc21ec0bf03be084a205ca1d08161fe4244848701a604ac3fe8013049618cc3c682790fe602fc0368235096a1ffc2fd87d10832084c02889ff0fee22b40e384d903f605742b5843c8bf7004c3fe824b148512d620587f90912121c069812b0ffa004c12586330f1a09e43f980bf046a09043fa87d10426014c0ad89ff038e076c26c87f7115a15ac0fc843d89f206da205c0130ffa092c077876b03521fd412087ff05221c2a13cc06d017e077c4fb410785a22002009c489090e2974009812b0c661ecc53186a8802712d44bd8a5d0dae01bc2fd847b04f217f421e8a53014e052c3f580130faa068c20c864f033e0efc3eb87d300520564354817b05f206dc3f384f5064e10442c4840b0fe1004e21e8a53013601bc2418489147e291413882a10bf6121c23d847d0026046409881070fa629940d380410ed1041e2418489147e291413882a103be085a009c09b0f6201bc009810714ca18cc091878f03be0222529c43d00de120c2448a3f148a09c415085fb090e11ec23e8117132e04c40128013017e067c3ea8a5314cb1f4c0d380610ed110f62418489147e291413882a10bf608e411d843d132e00940cf8489090e01bc23d847d022e04c423987610d52294c3ae880f02f619b4043872b07e611b623685f9890215ec2c7858c887b08e403785fb0912121c23d847d087a04c43198119004a067c3da81230f2910f60a5809b047201bc2418489147e291413882a10bf610f423d8447090a11f42fc8119004a004c0cf808903be203c354817f07761d522fcc2390bf2122451f8a45090609c414f8139023a29943da80cb01de1dbc0588a6982a626dc2754a658906122451f8a4504e20a842fd81a30d5211742fd864f047208841028a650eaa05fc533c22d035a1414279c57109e5299621e84470886121422483b90ad30f3c1b8440b8ad2102a531c0d70e6d2986221844906e1268e04a89a300bd297e00980410262046252ec4b5091228fc522848304e203b414f4a5b8912120c075829e94b310443f844b3896614fa25ac4b512f529462448487013629441094a5788fa0a5414344b5896a1b5a52ac9b709ed294e037847b08fa046c08b8489090e009400980d1030e29460ef8130949f129c41745458b1e151225ac22108e61d7422b84630969293610782928afb15fc2be45398b1e14e2525c45d043e08ba524c2f91129291e0e28848947f0a3c51f897a948b11f451f86dc94871fd43ff844b088611f43e88249047228fc3594a41852a1ff251fc6d704e61c2a28cc2930a32143251ec21f045928ee44a8329113928e6037847d03810496037847b08fa049251bc06f08f611f401780310f421efc092c0d1024a046251ac337082128ce3fb83e1100925e64bc876a94630dc4517c343082128b619b80a8945707c40f9882c94130cac1938a0894530f441b84a278356203a512c0d11359268604d809f13411e36512878d023e1e42512c12302421eca510c47d144105ce22e81729447029c2084a21851a092c1444a1f826e1f9a0b9c21f02e5287609b81350fa1286e09b87d693ff038c06780cb0f6507460e889ff0f2d286623d884f1312213250bc47b05ea0c3c17d802f00f528560b083c30335284e07187d6942306940d4876c83a307440e58810894f001403180b70faa04dc25349a9882e20ea031c47d00c6019c03487f5105a05244d444a7800a1f5402881b3141607dc04a84c9094e135c5008a0f80a20392506c3e11071282e23d8329065a282641c8989106d281e02889dc940303240678a00940b02ec04a4173845a05cc12a4a038b321432500c9ad0fe90c3e23d807313120bd43d2830f1165264e22e822d132611b24ffc1c90f2527f641c83c3115d27ee2c484bc92e311ec3fa8805078626244014573887212044b8857293f310143a449f7809202224fac58909e927ce09a8121012a01ec4f8c4c50b0e12ea4f7c06d008202224f6c47d0df127ae24484870082010c09749a78662269a267c329065a22ba256c52f012a12b426749e9882e21424f3c095058a13244f0c5770a55)) (q (ReplayFast.packedGroup 6 0x166426c856b099613c42fd81a705bd12d609080788813215c52e882a85bf04cc053881502c207e404a819b10b60efc20a887884eb0a3c13b8489090e04b413a840900ce12242438277025a013c09984090b32069c0d484d70aee138c067811d05be040407f8375096a205443781af029a29aa25aca79087a2094408814d150a206a204c2770352069c25a42df8266013c16f856b09b2039a16fc0b10972102416f44b5896a1fe2204c4cb0912121c13b812d016204cc053809f009e11ec23e80350812262417a89a7010e228445281c1063e212c0fc8094881300cc41081a908110b7e244848704ee04b4095804f00ba017c0d481a705be2084204c43d10d10b7e02380a7013e11ec4c482f505f22074043899884eb12242438277025a04740588133009e11ec3fa8067019e166426984d909ae161c2b58577096e132c27180ff020209d441c8989134e20dc41d883505a600d402f427580ce04cc225844306ea20f40a68249106628fc13a82e3012909de09980a7013e11ec23e814902960b7c20482770ac602c4419883d1412273c4168a39038a071c012802902320be408e883900d615a4148882f152e29e42b58795098201e22b4ca090162054c4ff84ed14da15ac3da84c1024a01e43ca45638296029c53388d10ac615a4514456388f6110c224806900d6158c4274a2994ce052c0a48133009e2a3442480b1150e299c05384430892080c5148856950f2a1c04a4aa383f607c442f4a8d8296052409980a7009e110c22480b1150e02540fd81fd14522272543c277081204cc02784c90aee135c07348d194ce09dc204814b029204cc04d809f009e11ec23e889910a602c403481fb11a2025426284c90b0e15dc25d84e709ae2a34071828f0522032400080cb10de04643e48213023a04940e380790f5523460a580a708f6149c4608989116a0cb420888d28a4f029c1928329116a234c25ec3d1082909de13b814b046a0b7c41e8a6710a603cc0b980a70146027c23d819f11a200a426682f911a60f84460427785be052409980a7013e013c23d847d0a4e02c4419899f1412273c4168a39038a071c012802902d6046417c880f023a20e403582770b1212f403c879514f206ac4174277898e13a404a827702a5273e16f899f029220cc05880f302e604cc053804f00d207ec04a84c90aee14ac4e7883907c229d2504c02f00621e5409287b4939f0b7c4cf80a7013e013c23d898905f220dc15382c305a220d24cfc47b1411149e05385270ad30cbc208899e8a4f299c2048149139e149c295852d0b0e15dc2b584bb099213642b48849150e07f444e84cd113515a64e7852b0aee13245338133009e2a8c058856910aa01ac2668095154b080c42b4aa3939e14ac2bb84c90266013c03481fb154302c404a4a9f814e027c027805d08f620844c482f9103e0a9c40e82c2953b299c54a8810939f273c2b4c2350296029c051809f08f6110c224819f034600a417c85691185273e533823501e605cc051804f139e0f840d18855077e0f3c4e0884c952b028c32749cf846a028c02781a3077e270445c88bd079e235a45cc3d1099a22e2204c9cf046a1022548c3bf0341273e0a587eb151e05243f082df0faa299c3eb81fb016204cc0278069012a132c2b58513139e1f6c148827e939f052c3f58a8f02921f8416f87d514ce1f5c0fd80b10266013c0348095099615ac2898133013609fc3f7c28f0431133605383cd0829102616f87d514ce1f5c0798173014e028c04f847b033e068c01482f90fde1f9c1e683e10fe10b7e079817302960524099809f009e11ec225844308fa063c1248a9508121f843f580b103fe2a3c2668a91139e02543c784c5098e00bc2c38589097612840d387d314ba1f5c0b082df0232047403c81b10d6d133620481a90fb5102605884cd152a03cc0b9814b0266029c02781a9034e2054204856b152d2a6e197899e899b026c2668218953311ec3664a9789b204cc02780e6899b069c0588a95029604cc053809f009e11f41478a9703fe2a6454d8811104a29e40e2879302b201942664a9b829629744298a5d0266029c04d82170822077c42b8797065e019404a827f099615ac2894a9983fe2a540798173029604cc053804f081215ac289827e951b04cc04f804f08f611f45464a97952a03cc0b9814b029204cc053809f009e11ec23e881b0162297442484090ad613642768a8d81c6054c0648a8c952b03cc0b9814b029204cc053809f009e11ec54a8239113206a40d38193032a02c442f881b14ba21240348411113a0cbc1f08095112a13244c482f90aee224c153852b05912a560a48a950352294254ac9cf0f1e00bc0a587eb151e05243f081ff016204cc0278a91012a131c2c484a1098a161c27384bb01e605cc04d809f08f611f40c882df023204740a9807915270a3c0e3821285bf029c04f847b004e032406882f9001a1ec43f382df024601ea4e7c14b0fd62a3c0a487e103fe02c4099804f15220254262858709ce04940d387d3139e09e2548c06900ca1f5c53c878e951f11ec193832b0fce26243f24a8d823a0462543c1490266013c5438a8b8f7e032c0724a89864e0252543c1490162052c44c8133014e027c027847b08fa049406887a10232019408e8095064e0c841958a171129294642f82390fb5273e08e81330fa6) (q (ReplayFast.packedGroup 6 0x26624cfc00114ce09dc3fb8133009e1e5c09089998fae16642b1827302a525c623d83750c5d23460fd8aa490331ee451182770002299c4568133014e028c04f804f08f60bd417c89a705f6206442b884b0406207404a481980522062452c38b10eb0b04530481d899215dc29582a70052013c1688a91058920660fd87b904ee000453388ad009e20643f1878f0fa200d44f9481984ee000453388ad0f7204cc02781fb012a13242bb84d7098a161c25b80a31032200401a82d100bd20662cc8235033d1ee651182c10002299c13b8133009e0cb418f84cf101a215c0d988cd134e22743d782510fe204842b1479f939a222a311c9cd0fbd133600086230f3e217c00284cd10e91e7e31180a70f3e216c20888788f6b0f8437d47b383f60944004800b020a0b940dd479f84ee000453388ad0c46210c0fd8133009e0254264857709ae09dc31187f90002299c42182510266013c24484850fb6033c0718563046a047408f81210f721e6c54a81e713411b2e25682c68477094436f4107854e041c1614237847608dc2b9465f93122302320c00114ce212413b88ad014e027c027847b0066057400681b7054e0f845244623841e00040538411000a120c24482a10416299c2768277090a11f43118641101a215c27881e702d20004533827714fe203409980a3009e067c11a827b0fe2144406789da8c83000405380a3013e11ec0d58641033e2a74522802902d20f84540464184ee000453388ad0266013c3208095099615ac289823504fd188e13b800114ce22b4099804f0ffe2274320862301291906203870a8c4706ac264881b0aee2a543f084d7046a1662267c4cf117a0c944624575898a0252278c29104a21902276caa303ea2122269c47b064e0cac32f44b9897208041018832897321040ff889c8947128c460443985221c1216fc3e10dd90006000809f08fa1f5416f87d7038a05ac0d387d285bf00040538a5900021f540fc82df0fd62a3c13b87d108f610e43f38375094f0f843a4443984ee1f440338133014e027c027847b13120be43f282a707861f8c16882c50a5615dc2648aa085bf000413b844b088611f40a682490fc21f443ea81a9034e1f6c3e98a5d0fae094416f81950d6d0b7e00087d503521f6c51182770fa205343f081a70fa629743eb825105be019c0ff80b10266013c23e849f08721be224fc7f108f6111c221847d03761bdc27a83d50b12262426387e70652025221cc47b088e110c3f883d507c226243f342df813e11f40ac8161038a1f5a152c2510d6d0a1e1f08848840f163c2ba84388327071c0da419188f611f454c82730ddd018e23d87048003081c24f80010322018c11a8a571061018e0c88207093e00040a6883d133e280403182770fea02c409980a7009e16644ff84d9024215ac3ca84cb14f2025441681fd14e9064624f82070002029c4178411094d00060a680b104ee04cc053809f009e11ec16f84b9050e13ac27685770ad6129426b84cb000206a40c981910ff221bc03380cf012a003419382a714f90006099804f00020392143c4b905be02c40998157050e13642b584cb029a02c413b8133009e06a40c987f910de019c1cb809510da216c51a8878850f04cc241847d05be08d4143848909720a9413b804f09a6039406580ed0f65134e09984c1819e039225cc2df046a053452b888b0972069c40c44b984ee1ff403380b10266029c04f804f14ba29944238153137207e427680950ad60c84193832b0982285c44142df84ee06a416f87f90ffa0a5425c42df826606a4058804f00ce033c2cc89ff09b20474090856b0972132c27881a705be0a543cf82791031127e10380b104ee04cc027849f0c4606a436587ff10be033c2cc89ff09a6047409085870ad21e8425b805f04f200cc40d46cb8c46127c0d381a90896110c124820704ee029c23d84470d9605cc3fc87f314ba1fdc208880d14660f844c4897107aa1b52365c133016207fc0d380a7009e122423d848300ce033c2cc89ff09b2135c2b585770972132c28882a1012a09ec208825101f2102420386ca8c47127c13b82070266013c3fa8833019e166431189ff09ae1e5408e811f0aee1ed428889a1103a20b40fd883584a209ea24fc277040e04cc027849f0fea20cc03380cf0c461e5441a811d023e1ed44d081c7103a20b40fd8251114a09e4407815d14aa06d2452c2770fea20cc41682510912120c23e82a10dbd207653c81dd103920d6311879504ee1fd4099809f009e11f42b18251105a071453c816b103b289c417462384ee1fd40338207016204cc04f804f08fa04840a9856309da09442b5882d098207040e3802f00f1158e06780670ac509d608e8a68840f11f41478207046a0a1c13a849f847215a413b87ff019e02c4099804f0c46017c24f84b68c4700d444845fb813e11f40ac8161148d15a613b814f06de224c168889084eb0a3c23e8207046a0a1c13b8133009e1fd44198067019e09cc13a811d0ac703fc25ac9b709c509d623e862302a21bc2103c28f016209dc099809b009e09d425c87f500ce166426984d90b0e15ac25d84cb14ee0254103880f006606ac4178831042629ec0e384b50f29081e13b87f500ce0a3c058809b040e20bc13c82130f2a071c01784b4897309dc04d81a9097208643fc44b9826606a4058804f00ce) (ReplayFast.packedGroup 6 0x6ec4e887f08f83137c01f8641099215dc26b814d026603f4128881c8c8313242bb84d7098a161c273814d0002299c4cc884881271f944268893019e288201fc6411446000453380f50f62024c07b80f9023a133413b88ad0266029c04d804f023e048401f832306520c3c3f387c50f4e09e44d08821038e05740da84f705b315dc26b8818807f048404980f701f211f431187cf0f5e0c7417182d9038e077c46686e1037220ac01f84f70f7315dc25247b194320ca442b464189be05340008a670c821ec43dbc8d110951ec613b800114ce22b4099804f012a131c26485890aee13d426b80f701f2047426682770002299c4568133023e048440c87b10f1e09e44cf4193823a047c09087c30f4a09e44d08193103d1e8e13b800114ce22b4099804f012a13242bb84d701ea028c42687d70b3208d40d183cf10a9190607a8001014e22e420a44df81ea09dc0008a67115a04cc027847d02f2149c0a787a3036607f404a84c50992161c2bb84e709ae19043db84df0fd51ede0008a6701ea05e413b814f0f4606cc0fe8527115a04cc23d83750f6e26244de87e68f6f03d413b800114ce22b409989bd0fc9190613b800114ce22b407a85270266013c0bc814f0f4606cc0fe8095098e162427a847b023a03e43db864111691ede07c811d04ee000453388ad099a03d42938133009e05e40a787a3036607f404a84c90aee135c29584c70b1213d423d83750f72262408f81210f8a1e9c13c87b713411ee607b813310321f923d1c4cd000209dc0a789cd01ea029c25e88808a4f029c23d8411153622d4293865e8c83262408f812111821f243d583e11342071c0dc462388f62672296c47b112622644c48375112905e650c837510a503d613b800114ce22b4099804f14461ee407a880d0fee1e8c0fe809481eb05e4511800114ce11ec23e80f50a5a1bb443a814d1092227440883e1112914b607a81790266013c311852d029a158c3f0452d8f72288c13b800114ce22b4099804f029e06cc320809503fa14b406787d68c831f8c311c7b9144603dc320814d0a5a1f0207ac0f502f21ee451182770002299c4568133009e28043118095142e21d2311c179099a09dc0008a67115a04cc263858909c2040406786230fc1280607a81790f72288c13b800114ce22b4099804f01fa280404a852d142f0534425c84903fa2272296c00114ce09dc09980a7013e013c23d814f036607f43eb885306ea206442784d905f215ac153852d05860b444254a0182f204cc264857709ae1f8c0a6881d90321f823f1c4c90aee135c262858709ce09dc099804f08fa053c3f184df82a6137c2cc47e38f72000405380a3013e11ec3f583750fce0be440e87e2902309dc0008a67115a1ee4099804f02f2288c44e884903fa025405380a3013e11ec17c881d112103d607a8641029a21d23e0c641099a00044e687b904ee1efe53388ad0266013c04a84c90aee135c40c87de8c8304740bc87b91446133413b800114ce22b4099804f109222740fe811f024202543df87a1098e09e44d085891036071c25084f50c811ede0e382770002299c45681b50372057441583e1153d05e60008a2304ee299c45687b90266013c468809502f21e8e3dc8a23000209dc05380a3013e11ec4e782f9103a20020bcc2770002299c45687b90266013c51188d1012a13242bb84d7098a161c27381790f4626621c6c39707191e8e0bc82770002299c45687b90266013c51188d1012a131c2c484f509c2133404d825101fe001c0da81c7042d148e17d82f482f309dc0008a67115a1ee4099804f1446234404a84c70b121384266809b0146148c0bc87a304a2280408280cd0f811e8e08f87b682f3148c08e817904ee000453388ad0f7204cc0278a2311a20254263858909ea138404d809f1022094408281210012001c3d181b5038e022450b82d30f51204608e817904ee000453388ad0f7204cc0278a2311a202542628587096e133442882d302421e5c13c88110066017a291c00114ce09dc4568a2311a21ee4099804f012a131c2c484f501f213342648577099615ac2898523024203dc08e84d71452047c40c87b0945309dc0008a67115a04cc40c899f8fae1e3c3e989a1032705740c94819809e0392378c3970de11e8e0008a67144623443dc84cd04ee22b4099809b0146011c3cb8a010f45148e0008a6711a204cc04d80a302d2291a0bcc2770002299c45687b90266013c51188d1012a13242bb84d7098a161c2738819139e28a4427899f13320ab426385890a62128426285870a461ee426682770002299c456809b013e013c08e811f04f21edc40880470066022c42582fb05a20b9c15f80f702f20032514ca231032273c13b800114ce22b43dc8133009e234404a84c70b1213d41288a49036a071c5144a49944620644e7825104ee000453388ad0f7204cc02788d1012a132c2b58513099a026c051815914ce2344523c19f046a1fbc13d4a29899a026c10b4a1784ee000453388ad0f7204cc0278a2311a20254265856b0a2613242bb852b099a026c05182c5077e084e0d18213046a0a3c13d4a01809e0254265856b0a2613242bb852b098e162427a82d105520b141df81a10346056411a81b5152609ea4e7c00114ce09dc4dcc173136f28cc40642ed87c20bb24ccc2770002299c3fb8133009e)))) (q (q (ReplayFast.packedGroup 6 0x4fc0278095099215dc29584c70b1213d427080f50f66212c000847b072a285e19a83431199212e0278a168f2703d43c9833b14a91e4e07a8001145e1e4c4d084ce8f27212c101813f00ce013c04a84c90aee135c3c98a6714af13043eb4a4794ce013c1568a4714ab0004524c47b0729291e19a8851142f0b4c16147939096080c09f827d01ee285c07a813f0406019c0278095099215dc26b87931453013c26087d49443013c52880e70fb51e4e000847b0f2606a44334a17840604fc4de89c7907206a443449bd80ce0b74417807108fa07140b58a2685bb0ab40278095099215dc29589bc81ef01c4033804f012a03d4000847d14ba29e40e081c5038e056407b89a105ba22ba4d0c47b0f270cfc1ca42dd898e162425084c50b0e12ec033804f103e1e9401982dc81ef019c0278095098e162425084c50b0e12ec3c98033034e20e43ca82ad01ed1e4e2638589094213142c384bb00ce013c4108793055a00bc07bc0f700f109f61018067027e09f441648a7809e271a425c0f5145e09c4225844308fa215c46280710832210442582e304921fc451f80cf04721acc07c89fe9097215c0388419108209c425c87f7827e019c0d187f08fc7215c03884191082069c204479f83ea07fc417427d8fae068e0678239140d03d63f180f513421fdc0558899029f212c3cf40ab8156019c09f8251034502ae05580b5029d068e46981fd08f6262445a832d00e6013c04a84c50b0e12ec0d1886f082e231c4d383310a461eaa0d1c47b1312229c46988b5065a07f40278095099215dc2958a1700b2132c2b58513000215a4463827d11720efc0d18235050109f6039847b054e0be404e827c942f234c45a832d009e20f41e182c68fef03d44d087f710a5229e23d8989116a0b4445347f780e61fda4d0c0b11341280641e88d3088e110c23e88b513a30f541e186f693431f8c07a88c1134222644e8879f907a1e7c00249d181ea212e4e7800108fa212c14449a18fc603d446989a114ce158c42949a18fc603d4469832900ce04fc0278203012a131c2c484f5107a268442983e104a205840dd49a181ea20f43f188d30652019c09f804f040602544d089cf835221ba4dec3c30591268603884c70b1212842628587097603d4033804f08fa29e40e081c50f56071c0ac802f05bb09dc03c82dd01ef03dc00645238396148a4cfc4050f61148e2918276913b224c1448295110120c6000847d0f6b20cc3da8288903b08d4146456980e611ec2b447ef817e0c622b4c331018e15a417c40f588f603d44c48a608f6b0a5441845e1836622722efc841035221e213eca6711a21fbc13e4277805e01f207ac99f0fc60dd44628a9b0282019c000804f08fa09dc42781fd01ea177c44a828d046a02c404a84c90aee135c40e45df909e11f412885e10bbe02a406387b481eb0dd44cf833301ea22ba37cc8c5088e110c23e86f884ef0dd413b46f987aa27f437c499f86ea22fc05a87e3118a2a6c0a080670002013c23e8277109e07f404a84c90aee135c3788895051a08d440e46f184a21bc24cec41710d11bc645f847d0de109de23e8276933306a4441829510d1222e18e804f055a222a45cc04f11170b4c162484b852a222a40ec59909bd20461df840e8fef11f420c81c5107a05ac0d388248fc710443e1c44308920d041b844b588fa01c40e2801d09691ed6434884f04e21224241848508fa030415087a703d613c60e584f0896b1224242847d00e207040e280a902d612d23d8c04f05a60b1a3d1c009058519060278159001605841628a91107115a600f80a8899b0cf420844b5818207ba187c47d109e09de0388419038a20e40b58193834e20820a7c7ab134e231a07ac8a5118100fe429879710a20dd44d3884e800302c40008277014e11ec07a803f1006262425e89ce8127129c44a403f807e03d413b800114ce22b409980a7009e11ec0a7814d0f86288c0c9809313120c3c26684e10b12131c25a8094899b040408180cf04a21f82187c0a7000203d40a687c304ee299c4568133009e1ec432080948327288c0a7814d007e03d4053847b08fa1e8c0c9830f13121f0451d430f917a133c1918121061d064e3d18a23014e000407a814f029a1f0c01f84cd04ee299c45681330136013c23d8095098a131c2c38589096e138427a85310f6a064c4c487e3019e041412888950ad20bb4001805e8fc71f843f387bf8f660bb20c9c89304a2064a3d1ca23014e000407a814f029a1f0c53387b10f45053e0008a67029e288c05380f50f8606cc0fe84cd0a4f2734423414f9446000426680f50a4e09dc0a789cd036609dc0008a67115a04cc0278095098e1624298803f08f61f8c3fb89890f7e002406782ed0fcd1efe13b87bf00011fde07a88808fc700043e7ca67108d1f2623d847d0f83094437747b5913a1f3c12881c7020a001c0da456384a211f43da44df8fd60dd43f3403f81ea000409980a708f6137c0a6803f0f861f043e48093131212f425aca3b04a212d43f883290fcd12d602785628127053407a82770002299c4568133009e1f9404980cf09691f26533884d097a1ec23e1c7c303f607f444984bd11391f0e5338849109a12f446847c1807e137c0a680f504ee000453388ad0266029c027847b012a131c2c484e109ea024c4c484bd0c821f0407f8007019e) (q (ReplayFast.packedGroup 6 0xf543a242fd805e019c19f83430676224c2f0889507860ab444588910a520b9e2c485308007000c153c31b063e0c8c18e8622800709dc000847b00060e5213ec071015106e603982f48327013c16982a6800704fc13b8067009e0cfc1a1833b0972025426485770a56000c41b81b91071000e033813f009e025426385890a6213142c384bb06760cfc050802f08fa064c16983c1115e0bf417582e707c2000c297419380ce04fc0278095098e162429884f509c20d0c19f833b005e064c45782fd09860b9a0c9c067027e013c04a84c90aee14ac263858909c200bc0c982510f4604120c9c067027e013c04a84c90aee14ac3f1827d07862974445819284ef00bc033804f08f609dc3658321103e226444981411312225420884b90bc2025426385890a621ed4448432188f60c8418e84a2903f04fc365802f00ce013c20884b9012a132c2b5854f103e0e3441e481f80ce04fc0278095099615ac2a7802f103d227623d8447088622f41ea89f90e891b2e13b802f00ce013c23d80a106361b2c44c8893028226241a088950972178404a84c5098e161c2c484bb0a622244001889d094e212244ec47d14f207043d081c705fe01f2448c2ed05ce212417f8a790f411ed623d8989112a0aac44846cb84ee013c01786cb0636019c09f84b9012a132c2b5854f0f6a04fc18d881f83460e3c3f547b5827e0c6c3d9c38f10790c3e017847b08fa20dc3778251061d1b2e09f831b0142019c23e833d068222bc41b81ff012a131426385870b1212ec27084f50a620bf417380030f6614be4268a7903821e940e3807c85fb0bf445044c3827e019c3d9830f909a069c52e881e84ef019c027831f05a609dc20884b9098622640a0830e898709dc20884b905a60c7c033804f027e0c3e04a84c90aee14ac15342c7905a29e43ca42a785820b0c16382a7055a05944fe88c484ef0b4c18f8067009e09dc44c883302820c3c2f084b907861b2a187c31f005e019c027833d112a0ab4187881111150c3e294852b0b1215dc29884c905ce025417f81f90f4229e44244277863e019c027813f04ee12e404a84c90aee14ac2628587096e0b4c18f804f0f6909de19e813f01420b4c18f8067009e11f4443809503f607fc187882d055a29e40e082c30f2a071c29782ff098609da443c04f098e13242c4857709c214ac1618883827e00bc0338009055a0414128830e805f02c4017484b800226aa418c4110bc103d63f080cf027a26ea017c0f508f6000401783948f6b017c00182c28a6703cc50e416588f603f603982f8805f059407a833f068617840178a6501fa149e20b886681fb000423e816501ea0cfc44e802f82ca03d41a18335005e225c07e886d000a08060d4883a81fb000423e816501ea0cd4017889705120a54443402f82ca03d41a185e101fa00bc00280fb882e217a017c0f5068603f40b285e1005e07f419d831b00ce013c23e89c707c2080404a80fb0df513de0d48838840313242bb852b03730b4c027852681fb059407a833b040203f444a89cd110503f607e820102ca03d41a185e1005e07f4169831b013a0294033804f055a0f840dc81a102b206ec29984f683730efc4458529042e16240e384f5037103f607a833b02ca000423e80f901fa1ed444a828d051208d4147881d93fe1f9a3dac31b00ce059407a83430bc200bc0fe804f01f61bde04a84c90aee14ac1698527855a0b0a100c16501ea00bc19d800108fa0804293889505120a54441452781ea0d0c221833f088e0f540b285e1000211f41f086f707861ed2100c16501ea0d0c2f0802f03fa0cec18d80670002013c23e80fb012a13242bb852b09de20c40b083c31116066c40e8894805f03d41a18165005e080453380051091080607a8343066a00bc0b285e106760cfc18d844708860f5407b820101f627b41e18417105d08060b389bd1339059e0fb8201105d03de4f48842805f05940178a670a4e2122017c16501ea0d0c2f0833b067e0cd418d8067009e111c22183d5005e059c42580f714f220b410088a7143612b207bc13501ed212e243848500ea0bfc18a847d0dc500be0b2831b00ce000423e80fb01f2212c01780f714f221241448295108d03de0b280f50686178419d831b0f2e03dc3ca484b82ca03d41a185e106760c6c427883901ef080407b402f805e0ab417f807b097e15dc295884a82cb02c40b24a6984720f843594a65866a0cfc4594a5980b202a23c9c8bf119a0f843c949d190ae29e43d747938582111c221847d13a220ea311c4110c451906000839482cb11ec07a800102ca0cec1ca416581ea000423d816506360e522b9c2390d6d130614886dc82cb1e4c0fd813f00ce013c04a84c90aee135c0b2856309821f9a0b2c1650f2607ec033813f009e0254264857709ae03d41e08411009e13043f841a3827e019c0d143c1867e0d0c45e416581ea000423d83950f2607ec033813f009e0254263858909ea29642b1816500b213242bb852b04a203d419a88bf05a619040da81c7133a027410b416594b2100c160879303f6019c09f804f012a131c2c4853109ea1384128844708860f540b2816793fa27b20b2c40308860b0422383d504a207ec09f806708e611f41bb87b307c20ba40dd86f703720fec0b0816702ca0f043b0857294b303d452c8a2f118929663c981fb00ce) (ReplayFast.packedGroup 6 0x4fc07d85e0832713242bb852b032514ce1608443088e0f5423d882f05fa21e2109c4110127000c017809314ce084c002814f0a66166609f852e8a6700bc001809314ce084c0028141829e1edc033804f012a131c2c484e109ea050416f82510a5f105c2f042df805e019c0828007041606d20a7c47b08fa29ac37741419086105c42b40938582000c017847b088e110c04983d5029e04fc0a085e1082e20bc43782df07860cec3a183e1138d053e001809302ce019c000804f08fa02540a784c90aee13bc297828d133608d450a8a4e8a5f053c001802f0a5e06a43e488328a5f1f2442f41678972059c4cd414f8006024c16f84170bbd03de07b88568127000c1a180930282273c41e40938006053c0d78093064328ac0fc882e8127000423e809305120cf4190899910710c86033804f0ded053e23e80a10006019c0a781c502d60c8429781f3144d14be00182de86430cf40278095099215dc29582df081e0efc0d4888b10710b7e417827d834e20520a7c843035220b2049c33d0006024c41980ab8352217a049c2d30006019c027879f110e0252001c02f000211ec001805901260c6c0558411153609f423d8395118d02ae18d847b063e0e5419040938a66024c0018a6700b200bc03380f30002013c244848708f611f4055852f05120a341478235029e10440d982df03fa0254264857709ae16640638569015201b42f5812d07c216a409087a685bf000442887d7018e033c05489ff00da04843cb414f80ce013c16f814f03fa0254264857709ae166419987b48b33013c2cc87e88a5f02ac049800314ce0164017800105ce10442f787c90a5d17be44b85e1018e15a42f7452f88f6214413ec0c704f90b9e16f87c9112e0ccc449414f829e233419988bc85bf2144199884c829f0cdc1a088b28157000405582df08222294524814e85bf02ac001809314ce00bc033804f042606cc452814f066a0cec42888bf03fa02543d182e7098d02ae049800314ce00bc0338001009e02ac20887b7012a131c2c485310f661f7c033804f0006299c05584110f6e14ba055c0930006299c033804f05be197c3db80950156225c19a88988157131c2c485310126197c0018a67005e019c36580ab066a0cec50b87a3117d197e1a18337118d0b7e049800314ce00bc16f87b70cbd1ece42488970bc215a43d1889485bf11ec23e8337112e1f0442840938a660b7c001800108fa0a3411a89cd04e2024c53387b310610b7e049800300021f8c3e7841105be22644d0889285bf299c017800108f60e5416f481f809e295a16fc47b08fa22d442988d31312094416f88c08fc7024c0018a6700ce0004027847b0f9e10443db80950fbe0e5444c47df898e1624298800314ce000423d8395015700bc03388d310a602ac3d188c08f9f000c5338067009e1f3c3db8095099615ac2a7802f07191f3e049841085870bfc2f340938006299c000847d01260a344e68533046a0b0c19187b303651ed62cc87e48f67019c027884703fa0254264857709ae16643ef432386822202161c093000211f414682350a66019c02782d3042606cc452814f06760c8c0fe8095099215dc29584d705851e8e15682ec85870b0c00482ad01d21f9a191c003139a1f3a109c44908860b041a183708127084c049813f0c460cfc44940938426000c5338323005e11ec3d18849112617844c480928f47000c53383230f6e019c0278095099615ac2a78213005e11ec23e838f0f82214c19f884c8427084c39ec13f027a1f82109c00314ce0c8c3db802f00ce013c04a865f098e162429882131132178419d8895055a2242109c00314ce0c8c3db8067009e0254265856b0a2613242bb852b098e162427a84e10cbe027402c802f0d9609440828009000e22e40da83bf038e084a365ca6710a60cec26485770a56299c523884e8cbf019c027852f812a132c2b5854f0a5d0c8e0018a67005e11ec23e83430682188c191864191261f044264623827e050444c44c3872e130a191c33d0686000c533802f00ce013c191809509860e5c44c81fb10a5130e23d873c8647204426485770a56131c2c484e1111622e4441889480070004225844308fa269400140f5872e1cf2001c00301ea225c063802f000211ec19184110bc2130c449805b131217be44a80a9050f11ec03882870bd5130e2f084c310650c8e00180f5112e20cc017847b088e110c199833711260f5417e85e081eb00bc000847b01ea0c6c1ca83228bdb11ec18d8640864711ec13b8a9b11a60cb4194865f113909de18d841081eb03d40018a55005e11ec2238443066a0cfc1a18a1714ca0c8c41d40f5800600bc000847b01ea09dc41d80c70bda09f62f780a884ef04fc033804f000603d420884b9012a132c2b5854f005e11ec23e82770f82016c0008623118e214c063827c8c4704fc297c02f071d0c3e090897084ef00bc23d844708860f5413b889c81eb000c017847b08fa03d425c852f061e0ccc41d86ef04a2214452e81a7104514be09f8067009e0254265856b0a9e00bc223844305820f543d9802f08f609de13b82fd87861d1213bc02f08f611f43e087e281eb04fc0018067009e0cf419b8341117e20ec45982ad03fe025426485770a5620441644003854e000c419827700ce013c17e8411097203d2261c47b088e110c16083238786))) (q (ReplayFast.packedGroup 6 0x324027885711a6084c0348a9b078313642b584cb15410a9e00187f5054e00ca1a2c02f08f600040f8c39510e9064e244848708f611f40f84033800626e2017c007005e00cc060819314ce2344052800714ce0a1c23d847d0142000408d8025019226bc08e831b033e08d41a2856901621fa44288069140d0d1604e800302e6086414782fd068a0f8440e434593fe1fc217ec9ff0fad0a1e00181730002201c40685691465064e001802f006603040508007000211ec23e84b910ea064c08d80250192071414389890ad222ca143c0b102cd064e4038333100500ce050800302e6000423d847d066a285c19d8807117e046c1f08025038a2142017c31b014a02840038001009e11ec23e80b5005e064c060828714ce2344019811b004a03240d082fd05ae262450c87e500d20254191c19f099208d44ed42fd94ce000c1a38173068a0f3c42a88d707c2230a143c02f0326030400384b9050d064e050800302e600041e089a10676064c1f088ae850f02d418d80a10002013c23d847d0066046c01280c9038a059c16b8989143220dc3f28069047227720b3c31b000605cc027816700d20254264857709ae084c1f0883905d61f9a109c04f0fe20bac4204167863602840278167105a1f5c0358239012a277c5094033816a0c6c050800302e6013c23d847d100620344c48a33100a297453c81c100d61fcc3c881c7012a00cc17f89f100f900be05280a1000e000c0b9800108f611f4143811b004a03440e288d1042606841df887506760bb416980b506360284027802f02ce1f1403480311345084e23e80a108f6000408d8025038a032400181730896110c12488750676084c176c1430fe21f9c155c3e10fad084e46880b50636000c0b9804f05560b7c0348095099215dc26b8213009e0f0c3f882eb8472038a155c2c10886111c1ea80b5063600bc41c82ab0fcd0b7e42b83c310590aae11c86d4850f02d418d800302e6013c4068203050e299c4568a330676030404a84c90aee14ac4cf4287800620340b987f5055628cc19d82868557000c153ca5d034e1fca143c003101a1fd41e182c10886111c1ea8203016a0c6c02780c10bee025426485770a561ec2003c007082109f6243847b090a01bc03680730f220c541618804840307fc41641f180de26bc08d801b01a202a405f81308393270c25b41478006000423d847d0ffe212403781468327000c000847b08fa200c0a3884c82cf000c000847b08fa20144278147911e046a060c143028e1faa017c04f00d612b444540038162000a004c8330bc211ec223844307aa224c1e18742800f0d0c3e140038006001c01780090366001404781a9141500be017847b08fa03043e0816683230a4436d4167800e002454d85ed1131018e0c880628183001c00180091536023c049832d065217b4060414f8522018a060c47b0945024e42b8071083226c2047c85b10f1002613b80078006053c0038009000a059a004c0070126000423e828d029e00240f88a35046a019c3f480cf027a281a004c14f012628d4428807108320802003c14f0126000c0178067009e11ec39e819314ce13b404a84c70b12138427a8531000e072413e87c9112e17844498989112a0a1c1f082ed05d6002400582fb020206dc08e81c703961e84060808e84fb072400380930e7a019c027814f0006064c53384ed012a131c2c48531098a161c25d802f08f609f444b85e10f46225403989a70662148c3d0427d839200bc3e441c98e7a019c027814f0006064c53384ed012a13242bb84d7103d001e049873d00ce013c0a780030326299c2768095098e162427a84e104fa001c44b8337082a0f3444d4007812600bc033847b08fa09442eb81050206001c066811d036a071c0e581c9146a1f1c3d488230822012c04e808884fb299c4288337082a0f3442a4213941a21020c9c73d00ce013c0c984b9012a13242bb84d7145206a40a74193946a053c0498200829f024c001802f000211ec436814f032621e4109886701f60ccc25a84a71085084e002882f10f2122423d84470886121423e82c107860f543a186eb034e20540d783e1036221a432e89a703d5064e0a782710126000c4368403066e20c20a7c003005e019c027885f027e064c43c8203012a131c26485890aee138427a853109ae053c07d821314ce1efc421421390be04fc510882e829f000c0c9802f0a66299c0a741938126000c51a886c81270a9c049414184a208e435740fb88f615b2049c00301f60504002899b082e024a0b3c1a9149d024e049800301f60504002899b0a4e059c03380f3009e20bc0c984ab0129064e26385890a6209f423d898910d200bc03382ed0556218a0a0c141082e03ec1098a670f6e019c02781410a5e04fc04a84c70b1213d427080f30325084e07d81410a5e050420b80fb09721fdc420419390ae29fc16f4141800603ec0178067009e217c43c814f027e080c0388419012a20bc264857709ae288207dc093000211f40a0828d01f6104412083228283024c017847b08fa05045338411068219020a0c09301f703ec2088341035220da07dc00310ce0d042084093800600bc23d844708860b041098093000a266c1ea841705fa20ba049c003042600bc0498a67029e1664109809314ce00bc00181408127000c109809300ce013c25c8193012a) (q (ReplayFast.packedGroup 6 0x110c124847d04a201dc41c85730fcd01de22584430492001412880e5018601dc0a382390ac61fc2074c37509be08e441e407784a211ec23e85c70b921abc35982e305560f8417280cf108205840d180e909b2135c2b58577095213e4271800d036a03fc0168077038e047404487ae81f7000407d877901de21ea07dc4430126111c1ea80c90066112c124847d04a203ec41c87e7118a27f411c86b081f7032404980330896110c1248005115a2984524833504a211ec23e80fb0dda1abc1f08141108103ee12880fb0282051e2b188408283274c0b082390fca1fa43f882ab078602e424f40fb890e121423e86b305c20c4435640e5800211f43b7876914d21e2a064c0930066112c2218249109220b43eb823901920b041b7847b02f21b32064c447088621341ea82df0da9024e2258443049200042438485146a039420587ff100a1dac3fa87d1100e015c061823901260d04054806d019209f2072c47b01ca024c02d82c106820e5451a844b08860924243847b090a03ec06180a900da0c540a088950a5a225c16187a0828311ec23e82510b92175c2ed85d509be0b8411c883881f7112c2218249000211ec23e876f0ed21de44bc814081cb28d4225844304920004243847b090a1dc4424884f105a1f5c02b80c30472024c1a080a900da17442e780c9862a0b842e5409388861124518405d86ea1f22019c9b70815002600482c1066600cc44a86f1118100ce01988990ac6234a019c47b06ea0b9c3e485e1072e0f8439d40098012225412886f88013002444c88d304a20f84500400986ea1f2400483e10bc100be05c8896804f000405c8780800b00140fd81f910650016100884880070dd41c6400188fa0004017805d05120a341478235004e000c50e80c90676064a001c027000600140174027805e00cc001c02f000211ec23e800300e6024c08d802705f20cec144828d051e08d40644003800211ec23e809300de046c01281c5012600bc07281b300ba000c0b98a1b07c2287a072c02f000211f4144828d051e08d451780c988f611f40378001023603244d7811d00ba27fc09d87ea80bb00bc02e80b101ca03ec002c4cd000903ee017805d01620394000847d051a08d4144828f14ce01cc23d80fb135e046c0b38193023a032419e82fd03fa06ca07dc001005e02c40a380e480bb00bc07d8033800211f4146824114ce11f40198001005e0a3402e8a248067001c019416788f611f40378001023603244d7811d005e0a3411a8289051e299c02c804f03260bf404e8069137d051e23e828d0482000c3fe40fb81620396017800108f6112c221847d01ca0a24146828f046a03ec03789af0236091c08e802501920a540e2832105f903ee23e802f00020a2400187f503e629043fc40e581ca00bc001817301f6101c0d940fb84ee0396049847b08fa01bc000811b019200944d7811d005e013c144828d038a0a3c11a82fd00d226d2055c58709ce054a049c2a7109600be0018001009e11ec23e802f01261ffc42f87e100de046c0588025004e0324055889505f20c6c19e83310676051c0e287b70bc22264034814501ca0252055c00301261f843ff847b08fa01bc000811b0192006c012802f016205cc03580ab1066299c424828707c2178408380fb028a28bc44c40fb809e03ec04a410786360c9425e889281f7013c19140ab805e02ac049c02f0126059c5338287099a04e423d898900e6000c000844308fa112408380fb1005041e23d898900e60004221847d089203ec08340e5809e13242bb84d7082e03943f441078006013c3fc88ad101a02cc1968095099215dc2958213020e0592109c003101a1fe419889d482cf00bc049847b131201cc000844308fa112415380fb8236009c17c833b06e1024e0018173000e024c53382ed000e024c533803308f611f403780010236032405888d102ce013c10988af0fce213c03480fb012a2a6c1b788c08427001c0498a67006611ec23e806f0002046c06480b111a2013c0358213012a133c193832906de234a109c00302e6299c16e40fb85b21322049c139005e059c04984f701f5024e00384b9005e059c1538213035e0bac047832901250bae51c81c700d611ec23e806f0002046c06489af023a02c40278095098a13242c385770976135c17581a9141201e43ca81dd144d0bae02787db05d620ba109c3c10806084a153c0030ff206a43fa4167800e000c0b9816714ce02c417688d1006611ec23e806f0002046c06482c1099e000c0b9804f054e01ac04a82dd899215dc26b881905570aac3f842a7809e213c3f38069137507c6434884307c221e20b3c139005e001c25c82a708f611f403780010236032401280b103e211f40e28166854f0b042678003101a20143fa813900d6000c3fc80b305b90a1e55184ed108500be00181730002013c23d847d000e00bc3ff87e10bc201bc08d8a37004e0a1c03481fd07c222544c482f911260c6c198833b0162225c44c82d3028a268a143c147005f001c000848708f6121401782a714ce064c1438033068e01cc17a87ef14b10a9e0178003000211ec23e8345054e01cc4c482f91006009c08d42a7800e00bc0008193054d100e1b788bc878311ec23e806f0002046c064800302e6013c035832907c220b43eb82390782038a109c0c108f611f403780010236) (ReplayFast.packedGroup 6 0x4fc0338291016e291417182ab00a20254265856b0a26051c1f081a31059051e09f884110ae08e441a40bb88fa07c453589b28157120c2448007054202ec0d9408f88f611f436d86dd06ea0f84469403f8906122400382a100121e7c23d803f107221a44628053052202dc0fe808f1182064424484870f4e04b407d408f827e019c23d847d1536025438286df098a03e4055403f800e002401f808f0176030423d8147072a210419a89a8828f11ec0a38191872a01c423e83350382077420b81a51045051e038847d03820774064c1a5105502ee2418489000e0a8405d80c9026702f44e540c9800211ec4bc84388177120c24482a1090e04b414880bb01f61eaa047c79f00021dd4417808f0192010405e800112fa1dd2064c79b015a068c3ed40c180e21224242847d138a070205dc44b0886064a01fc4830912001c15080090f3e04fc03380c1007e03d402b80bb00da02f40548335067e274c1008251032204cc263858909ea03240b08146819302f4020806d090e12140da81c7019108064f48856817700fc23d80bb066a0e520c8c793116503ee090862881eb000423e878b0ee20f8412884c0807f001c24184890542080401f817902061e7c07d805d1079030623e81f114d61bea004c00908fa01c40e2816b000e030441c8869034a2082060c0070012288c242848900e211f40e081c502d607bc00e800101820d0c05480bd03221dd2060c48309120a8423d80f5032202f40548337042620ec060883c8427120c24482a10896110c124806306ea06944124191800228443b740f5800211ec3ba886f017a0dd4054833701ea21b2004ca23001100fe01f883d06ea0642100c4830912001c150882d007e0392004c007001207f6427825110d2122424182a1052211f436f400980120cdc003848908f6120c23e82a103fa20b4417825105221b6c1ba8395107907f60048a2f007d03a62658094807f014c2418489000e0a843cf813f00ce11f40bc803f04a206cc0c88291016e1b741718095099615ac28980e91069064624184890542112c22181908367112c221886f03270dd40c8c24900c500fe03a848309120a841a38843007e053a0bcc489090e121423e81eb025a05e4128819303220dd427887aa832311ec23e8190832711ec23e879b10de04841ba861c82f311ec421879710a6048414883750c49040e000847b08fa1dc43ba897904a20642004c009105a0944003882f091211ec241847d05420a4436d8375020620f2099c31d1409002600380090f3e122423d8483054202ec07d810386860e5207dc0bd00a604fc03380e504a2058407d84c70b12138427a81b5038e27bc08e810301fe033c26f40fb81f621b446380b7151103ee18e80b90129039623d884310a62144060c29106ea0e5c38140bb8896110c12480c080131e7c09f806700021dbc3c087710eea014c05d831d012a132c2b58513027e0004148883504721da2003c47d000e027c09980090ffe20143fa806b00a607fc5118033101a297453c81c106521fcc3c881c700720394056807681cb0c0c4004009800e027c000847d00121de407280fb1091039600480e51476178425c8007106617ec44a80010ef204cc04d80a307c2272402980010ef2019c3d080ad012a131c2c484f500c206dc02281cd10350326188808c8013001c04f80010896110c23e80090efa20e412487e70472032407d884e819311f4152400981ca12e4003809f0912121c225844308fa09240048a5d14f2071409680c900ce000423d876f0ed21e2c3b6876500a608e41948039024202b430b89f305c21852004c0070896110c12480e50136028c00489c90896110c12480090912121c23e812d02f209440c983e1147e187c36e8a5b0f19064e23e88410f5e1fc411c81210c2105e641687970fae08e4090861882cf0004244848712f21e0c3e4877114f204b4187876481cb288c00340c18912121c242847d062a04b40b38251018205e411c883b01ca1e520bcc47d0fd203943c7416790a220b43cb87d705fe048411c861281cb048417f861a818311ec23e86b30d5e0b84356409381d604aa004c0010ee209440724007800211f40048071038a001c064876a800f11f40048071038a000400380c90ef1001e033800708fa002403881c5003a07040e38a7914ba04fc060817302ce0004049877c82e7031c19980a882cf0024038847d01f70714064c01d002a030c030409380021e2c194876f00a6024a060c007097211f40048071038a007453c844b0886133c1248a610192030441c87e7117e1e9c05781a2818312142438a79062a01c452e847d0382071c0e280670886111c1ea84cf13a605640d780c101f6059c163883b101e0bfc057803913e5059e2428487062a08e43f4878f0fca0bfc1e1872681f729e40d780fb02e60b1c0b3883a81f711ec07d86c882e70f0c45987a502cf0bfc36140fb8da60b8435e40c180ce1fc446689d1081222f406780c08193031c19a80a881830ab401c82ff015e01f400687b9097d024e000876f0f021db43b281ff00720bfc057807794e601f2004c00900ee1cf4019407780ee1ffc51780c080ef28bc3114009915a000423d80930066032407d80770ef222542f080c307c200241ca814180021de4160805b08f614b40308043008227ac3c6862c80130cfc00440778896))))) (q (q (q (ReplayFast.packedGroup 6 0x120208cc5950901045e2c68480822b164c24041138b221202006c4a90019041e252800c820b12840064033826a00ca081c45d147903fe03982f0812301b4048408d80da023207dc45f077103e602c819e81ef01cc17940f580e60bda075c0590341039603881c4819b01c40df40c988fa097a061c47b06f9030623d837e817b11ec1c040bb80b60b32045c06d0115022603680888157117c1db409b88be0ef204ac45f0775024e23e826080ef11f412e406380de0452030c06f0225017623d8382808b0314302404180021e0201cc0010ef500ce03380cd023e03fa017c5050ae213ea013c1290932049a00ac121023e2452009c067020a06ec4bd84e48017154428a400789de15dc28840058546123414e4003800a001c001803900ae002c04d80608017000c01c805700de1224243847b08fa26bc08d80d1026202f40304005800200540008013000a002c533828709061224150800301de01ac0008775016e1da402881430522009c3b380cb005e052c3c18327137500be000876900a209d44d7402780021dc43ba8489090a04943b281eb03961932005c00100160056077877880170004005801381de1df2005c0030896110c12484830912001415080ef00c603cc00982e300d61e7c00a806f000211ec23e876f0eea02dc3b4823902860a4404a84c50992161c2bb84e709ae00243b380d114a60462004c0cb01c5001600280030012225443d80f300021de402c80c314ce21240138013033e0f8401285e11446265a004c00514ce016400184890896110c241848500120a7c12281170c9e1462004c00301e6002c00980ef000a299c000877d0ee200241f0878a8017002c06180268017001400180010efa00243c5800b018e009e125821880170004533877107c20ca40fd876900a204e40358781004e0254263858909ea14c40178117038e06dc005815d05d21db417f843d0ec900be265856b0a2607ec09c8235051e09fa004c0090125001e0008776800b000c003889500021de40378489090e11ec23e800514f207140128119026203ac43d400580d603cc3f08137002a112c22182490026001442483e10bc228d444b802f063a0254264857709ae21ec09b80010ef203ac54540078006112c22182490912120c019829f000e00fe06182188073010c0378489090e11ec23e8a5e806703bc003401580a2014c3ea400781e6004c037800108f61dbc3be876900a607fc03581390472001c3c5832907c21dc451c8a5d14f2071c3b68765015a00e403b82e10d99001e0358053000211f451a8781004e0c7404a84c90aee13bc408819b02b205840e287708007000c0038a670066202c004c3cd081d000e0038a67115a01640008489090a002401f8779112a217c42480030bc20f8400a80c500c2010c022804113d6079c0e8878d0c11005601f8895000e299c45680090156000e51a8107026a217c05b8a67050e00544498055012a132c2b5854f112e10441a18003113100fe241848900120a840038a6708fa00fc434884f052208ea01fc0070012120c24482a1017600fc02e80bb04a2032406280c0811f05a40c5405d890612241508a67018a01644e4884305221224243812d01f61e5a01fc0070012120c24482a10176299c01f80f704a2032402e805900c211ec04d809d07290176072805d04a221bc148808e8193121c23d848508fa010c02089eb0f1a0c5c30e861f05c2186a01fc0070012120c24482a10176299c208809d068600fc0bc40c180b2018205dca6700021dd40818a2f01e900260048007000202ec3bc4009801200043be80bb000d002600380090176299c000878b0ac61dc2004ca2f0011024e00087868013001c533800100121de444a88491132030c1ba80930bc20f840a088751125024e44c8a350986225a004c00101821df40618219000e299c42780010efa12242438483090a0a7c04980090f4e04b40f688210242073430640c1800e059c05dc0c30432030c53384890906121414f8009012607b410b4093818600fe02c89c8802b0d0425e400980b2092c327400780121fd440280070ffe1e7c3fc848909060a8400a803f012620344ea87f8807f1ffc3fa840b007e0b8c0a7403f816e04e4029806b012a13242bb852b0686103440583bf079627044014015800e00243ff87f50f3e1fe405b880500d604e4029880909a60254262858709ce0a44000876b007e28d401980710029024e000876b018a069430287f2807f202405b8807072e055a004c009000e22540338135007e28ec43d885f016e20cc02981f3012a131c2c484f50bc200043bc80570156031404980611092004400a409383e600043bc8489090e05841f081b7038e072c3d0809313dd005606280570912121423e860500c2005402081ef038502ae2f0885f082e225a01fc833145e28d409a806710be02dc02981f311320c9c04a84cb0ad6153c1ba838d112d002600384890896110c24182a1001220e4434829104921f9c11c86b8801300fc04f84830912001c150800908fa02ac1c580bb038203040ee844b08860924031837708e603e41488a4501920f7c1ee813f0ec21f5411b86b8827f069435c82390fa50326064884081f3112c221824900c60ddc23e882f0ec6294435c8a3f06f21adc03180f90c32021c36140bb8896110c124848309120a843cf80bb00c6) (ReplayFast.packedGroup 6 0x15ec118c5010369074e13481d284430ffc24d4035855200d210cc31b0369080614781d083cb09bc15141d3870e044409541d1813208620e7c265054107261c3849a838b029404c835680bf124c02f413d82720722067c26912e5019e09e80cf023e019a094c1290a91048613282a4811b10a42158320808f125c24a812d0256011c04640e184020712013c405073e074200cc26f0802021c0f5401588ba0cd2009c0190bba00542e48463004e09c4235846308ae16d41b3807100de15ec2bc850b022e11dc2188475108a1f743fd823d03f2058409e80cf0025009e00c80150b9216d404b8023041603e410b8935128a08e44a6401980321802010c13f03250066090802101c2006401340a187120c52013c01501c2118c22b847900da01c42d0846b0af6140408b810303a6073c48f40198442115c23c80a1013e0064036806f04da04b40138231070e034c13b81c1029e046c1fd833881c3115c23c806d00de0ba42d1826d0b9a046409f812d004e0e1c0698326804300842e6812108c6115c23c83f508d90086090801503ca04fc08e847900da0084008826101ae03840db842908d62444161857a84c3174c22b847908de15ec178811683cb115c23c8583023211bc1744121802a16cc2db81e50b3e01b4010801100de16c407080d7125a048448841e588c609b41304157845a055a00ac60105da00540f285b3058e088423185b70b3e16c406b82cd859a0702163c5b308c609b42db826188d615ec29c806d00de04b4013838701a60ca42dc425181a609820f2c5d308c6079401180f9052a01b403782c7004e094417c42c7858e0b9217cc4790b5a0bd61f4833a858f118c23c80a1013e0064037823105ea0cea128c2ff058e094418741e584d601b403881eb03ca0ffc17c431b824a141200ac6010b92118c13a82ed0b6a0da430085c906361694135846300da01c4011806f0aae03e4235858109e612c400a817706d607ac1028295035a0b1c1878239023e0c8a1b5c3e707fe176c16485d8802b0c6c2d2826b00e601b403881e503da081414a83e705fe0c3c2ed801507c2106a1b4c6010b92034c237857b0a0216f41a2c21d03810c6e18d8177068a034c2de821d0386053c2c2846e868b01b4037802685db180417683450b910d9e1f785da868b118c2de834382f608744c9430f80da01bc18782c6866b140c08142ed8c020cd41a181c705da0d1417282fe868b11e419f85a2868706c41a1817b0b890d0e2e8846308d617142bd850102050d061668102867f118c19dc45708d90bfe17f812105fe01b4038811f121d098622b8119022604fc130433987de17a219ac26d0142027c00c806d00de009c096823101a60e1c13b8a4b0a0e053c09f83350bca0ca42f3433588f2115c19a427788f2115c2df85c10b860fec13b433587f6046a194c35d036d0c9e0db835d0b9d0c8e493812112190c860db831d8382053c2a0431b84da01b4038806f03da1254096430f861e08e44938123122d0c3e036806f1252048c48c405f80be07b2181c56f02290bfe036807100de246c091892a85fb0e8422942f98022008c0c542f7822a12c420e42f587d20fcc2f442f388f2045a178c5b107de1712176c3e907ea16ea164c39d02f10b1e036806f058e0b22166c14f05990bae2c1846e85d30fbc2e842e7843e25fa172c02100220382171c07300de0b7e1af80bc84ef0d7413b811285bb0a240c942d988ee045a166c58508d50b26497812312390b1e08f812112250b160b780ea85871174280811703a606fa12bc38504ad02fe02380bf03b60232160c14904b20182080c39d02010aae2fc846e854f08344bb405180a226ea048c09507fa0ffc048429f86720a7a073c13713ca039a152c283044601da151c389010e04c214fc2af01750a7622e811485330454258841e851b08740a781b4851304fc08c42878a72155c0c88433032509fe08a812903b90916234824484fb0e1c08880c284f704fc2c1846a84ef14ec0db42758af611aa130c57d036e10a4235425f874a0e8c015425d8222095e1af80c284ab099c24d4253823610942354249843e068211dc35d034508c61c4835904da02a4036812c83eb0e1405e41cb82a608c403c41c983ea0a4413d405f88be062a01ac03505a2072c0e4805e815f100418b407d828608e4071403b815e00ec182807c846f031c10c42338532126a118c9fb09d1078e1a184128367087c0d941e183c6078424d422f82a608b64fb8a0e82db05b40c34067941e2a0c03341e98552072a0f2c1e9092e0792109c119028e0e62100c135023107f61ae82b7032507ee2348248801304dc004417380b605ca0f8c1371031017e027805e83bb11d41f241d188ea0f8a080c459076501f6032807c80cf019c08041cb80aa0b1203cc06500f1066e02a82c880a7014c0cd40e780a2039a071c05101c501ee032807a838b0d444b341c388ba08c20e0c45d045d06fe22e82328377116c1b541b788b60da20dac45d045906ce23c8252834711dc1bd41a188f2095a0cfc47904a9064e22d8366832311641d7417988b20ec20b3c57f0ab1045e2c78116820f15dc083415d8b0e15d20acc5210a3d053e29085088297148427e41478aaa154a0a0c5550a9504fe2aa853e826b155429b41298ae2159a093c5710a6904962b8855a820b1624082411b8b2e)) (q (ReplayFast.packedGroup 6 0x7ce1f481f2849b11a402c424982f606d2121c33706ad05360a6898e847f117c1fe80ce834703cc0d1423988ee1d2211ac0d3025508ce0bd81708463118c0a341c188ee0702117c1530c6508b61fa866a840f0fd4336420183a204aa0fcc3fd012907ce1f983f50ca507c623186d683c725bc2bd843504610786215821883bf09c40e541db8cda0fe43aa41578302055a066c0cd130d0746069834482af11740ab41cd88ba1cd409b865a814b029406641cb8a3a11aa010c0210ab902961d280a4838b03cc09540cf88fa033a0e0c35d032d039e10e80e6834f05f44b74137830204da0cdc31d0375066623482fc832f116c16e4129825211ba0c8c18102e308740da416b857a0fb422d8119022601f409a816706160734026416185f2046a0aec3ef07da18da0abc28d023505561328223050603220a9c0d70111023610281e681130234044414788ba11b209ec289037504de23a839d07d626040bc4129843a098206dc47d04a9027604e80da81fb03f41988318800300042f1411f854a026a08ec0a701b5041e0798248820b0fc40334101843a070a07fc45d00fa1d5a078c109025903b623383d481cf081c13a40e388f2024622e82e680b7016c210842303ba04a40d1405b8b1602442a1805a81b7039401480fc811311ac2bd85010a720222065c26112d502e64c681be816f0d8c22940b1802e062a052c16b0129028e0c280948133115c22d8692812311d413f408b841e0a6203ec47507d601f2044c1b7086e070203ec39d04fd01ee1f8875280cf17e44b5406588ea1aa202fc48f00bd015e1f88056809b0fac0264063871209da013c3e9004d01861c3825c80b710cc0d140598446090a02bc17f02f101461f88190809b0af4080404187d20fcc1f88720807b0fd432b4037875200aa018c16f0199007e00f860302fe181a00fc17b02fa183a00dc17101d5003e1fb819080130e240984001800200240e2831b05a20b4c49c400b86ba064a000c1c50012000402b80310642058405b813701da032c01b832300b6002c1a981568017007c0f980b7026e032c05180570036003c03e823909b6278c00584eb027a054c127811d023e0184474400f80ae23fc01e82a9066a04dc00f80cb11fa013414b83db07b20e84117805700821dfc05180990036003c08e811f0112022c04888e903c20e14031404d826e032c02b804d0b3608b40a9805900a223cc19c8a6e80b7015c00080310012083c190405980ae006c08e811f058223a201bc0090002007c02b8031064207cc0b080b7026e0cd407680cb009a019401b8123045a05540a98353051e0a4447f88fd055201440ae805b09a20adc06d405180ae01043bf80a3065a0cac485890703c60a2c1e483c7047e0db42294031800200240768057038a0cd409b82a305ca074415281c7051e077c1918037024602b40e5401f80b2015c19388ea8003071400482d305a2058402c801f12920b44169896105a20b4c4518001053606a44a8401f80120b4c16880ed0146006c00f8389070a018c49f8067023e16bc2d3896b06ba0bc200fc00905a20b4c02c8949026e02c4076803101960294026801f00f60e1c07f895f00d60c9415681f100a2135426e81050a2e06640cd407b82c2002416882d300b2252405880ed01320134007808b1246019409185ab0b5e25ac2c1814707320cac07381a912b60c3c4a8405b806e0194065813700f602b425f84bb13c6041c0ae819701c500e60658a0e8013071400480b900b6016407880b900b6016416a82e900b6253a004c161034e0d4c05c82d5007203b4058804d03f204dc0ed829502aa13ac4f18009046a09320edc0ed017200e40d382d5046607e4065820103b508ce02d8059128d07e602d893683b7016c4ff823912b1069e01c81c5017203b402d805912ae252c49d80cb03a20a3c14a82a113fd00e60e280b901da016c02c811d024600e44a5892503b609e40d341db80b60164078c94b0352254a01cc0b905aa016c02c894701da047405c82d503b6048c02d89210146006c03181c50172015c07680d30132003c0458089080207e4078838500b6015c01c82ed046507e616a805b0352253a0edc11f00b624f20d3c1a71285058607680d300ae03c205cc05700b6238c07681370196283c4f184eb038a240c05c835302aa047409188db0172015c02d88e3026e032c507898500b223b404c804d001e02240e3816111e2076c1a9834b11ee16740f980e882c302e402b805b11c604dc0658a0f13c613ac26a89f500b223b4051801b00d207e40b080510a1a0d24127815500c2047c473407b824601ea19cc06902c2041203dc0ad00f50cd602d8057120a24041678908864f0b3c477432391ba0b3c46c432191ea0b3c47c431b80ae238416788e4862b16044b5429b854608ce0e8829b04650c3e14a81d085ff016c226844506e10be60a781be85e312cc0c942ed91620b5444f42e98352251a172c099042d0b1e0888223019103b607685f0854308e44ae40ed80ae0d4c15080ed038a237a161c39d07d605e2076c2a1014a02641ab805706a603b447d42a587b60f641d08094854702641ed83ff042d0a8615080ed06a6029404c805b05460d5c49942a386a60b440e2893085430d4c15082d1038a2552150c0a50132016c1ab895681cf08e40ff80e684ef1004043831884c3) (q (ReplayFast.packedGroup 6 0x87c0cf40af810e02ba051c401014502161c3808483030ffc0c0402588fa009209ec45b0279065610880a88323035c525410587d20fcc39440ff81fe04120c0c3a5030603ea09bc1370e19025e234809682d7077c0fd4165836207520aec47908ea1bea0abc68f02061b8a0a6c47708f21bba05bc467016d052e0378071130d021608780848293126c238812c827f05244c840258052009423d8991135a029c0b280028133117404c40f781d603da09bc6fd04e61b62085c10b018504660bd8102820b11a405b40ff844a089c01540f788d2091a066c6e902061a52050c087014102be1c480ae80ff01fc096408586ca030a03ac20f0605011e23383d2801711d439b40058016011c3aa8005008e002c03a84570d4a19a40bd801c80eb0fbc3344047808e01d40028085044619b40c081290dad0216354807580ea0014023822304360294042863e814b0fac09f40758c7a011c111867d000a118c03a408587d6053203ec1e102f100de2338453074e00da03ac39d07d6069a026c16b02f1011e002800b009a01d403e8047014a0204042866d0dae055c35440858102115c1ce8085026e0cfc33e40858cc20d740424047809a09a41488046810b115c31e80e70c7d01f61f581da80eb002c0db404d800a115c02680810209013600284570016013433681db039a1aa2026c005009a09a40888987035e0e1c22b847507d6044c03e853b05ae02f41ad8238809b09a40888987035e1c0432d8737010a1a540c08194800b002c3ab80050cdd011e08880cd04d2044401480c9050a0e1c030835f072202f414b835901ed001602381d708b2050435581810236052c0a781710db20484141824b035e001410281d4808f19bc0eb84590282046c0a7804704461aac0c886d8808f1d7439c804d03ae11640a0858b0a86046c0a582690d561c343a5818100ea1cb41c480ff01e6011c11d40ff83ae261c0d78118809b11641348111070e03fc4c3804d035e19ac03e82d705bd03fe1c3811104d21144111827d05c60e4c0ae404d828211640eb811b029604441348987035e013435381190e1101360888269130e06bc0eb873900160444355818101fe013416b872d06be07d20ebc3f907d619aa0cac19512c9019e22c8066839b060400e416b824a0c52073c46301cd02161fc83eb0cad01d623a8074801302140044119830208240ea407585c205aa023c2d7041a116408d814b03ae01d44b283e10232011a0dbc695039a1cda0ccc3e903b50656164814b0abd04fe0c0813584320b2208cc347062502ae1cf8465080a06541e2404d88ea116c4c0804c813f082c20d409786c2114a023c20d05ed005e1fe80aa8017011c35582690016044400b8047070e01940f9813f0d29011e00b800b008e1d3c0a0845d03e609a40888387023204d43968351025a0d7c03a80bd05ae0c22023c00b008e005c134811102aa07cc1c38097013e11d409fc2510255027e134811102aa0e1c0f886d7043a08d4166409788ba1cdc23a8113131a08043634047802e002c030845f04d211f41c3849d0936044404f813f008e025c0aec28b131d050623a875c827f09a40888223019a0d7c234825c81fb11d408b4031843a044c4c682488017005c07e815d00620504005868d0d0a1a4c34e81b70d4d002e07e8017006205040ae828f013208a400582ab0ced002e0ae828f013208ac00582ab0ce1002e1ae82b70332002c170813f05d619ea115c15d055619ca114c0fd002e00c40ae828f013217e4237867482831a2434186790d421a440a0869681fb00c400b80fc836f0d741708199856e0d340c98307024e14f20a6c4750461050615b810d88c6050207ec10d029a09543a5872d01fa1c520a6c1f3010208c4366823103821b0c15b86ba828309ec005410d821a1ce404082310d8d043608683fb07da195a086c71907de1942018c031002e1a5404c815d051e088c23e8119022e04fc0a0857b029a043434e414d84d20d740cc81b701e6034c0a6898b012a1254095410d8d0e1a0415b8995032e043434c415d82ba09fc31c419984761a3c17086a881fb0adc0e04031802e03f401840a584960662018c73904c2095422e8269023204fc11480310456029424a874b06ba08e609580d3036d08ae111825903f508a612a845d04c204640a08223130e03cc3a5823b0e5a0b843ae4199824200c40c3c283049905b61ae896c81fb005c07e410d86b6117c0cc40fd88ba07cc033808188ea08e200ec253029e06d4218842b08d9005e1348017029a0e241fe809502da0214025812e802f0ff40888017003a0204055401787120ff400b808501f9007600e8081021900f61f4803c821b0ff4134809514e2061c114807681db0874231823c803b0074040c10d0212044403783a50746260c146822a803b08fc1418109022201bc1c483fd012a061c332801d005203f404080a905320f6416580ec85330ff412184cd062108fe24e823e829b113c1d280cc813f027c0a64297803a02a2148c06f00460332147c47708ea1a6a146c39505fd0a2622b806684ff0fec345422b84d208ac015810d019908ae114822b005509e61d2817484ef11744bf426188ee11d43a342538b0a094a07ec0fd062d084e1a8821284bb117c23e8229074a114a103c3e9040d08b61f4822c84ab09541f683ef0ca9095633583fb0e51) (ReplayFast.packedGroup 6 0x2a04fc3f5013d00be105817b02ca00bc08c4173841e082c323402b830a060c0154167860a0b3c25f852513c20aa40ef82bf077e0672028c39d12da151c0b3805082c311740b040f582e60f5206ec2370031026e0de80f4802f005c06e81810056061404d417587fe0e940c1809482930e241fe814881bf08541ed8940801309b400440b18e5a0af439c400981be0022014c0290161047e52581c5033d01f603e847507d60a2203ec07d0d5103d61d4817481cf0fcc109404d85f603d2007c0e70016047c0bf800f0e560e741f5804c801f05fc0fa800f073a0132007c00f0e6d047e005872304aa07d414440e780161a94347800f0d2903560f48457130207a40bc8427067502de352808d8da20234334405f816e039a019c26f01a9002e01983a103c206940f9800a806700cc08f81a48067063411a822b04b2054c23083f300be18aa005c289084a10c423a8065001600cc0c98632831b078c0e5403388d615ec19d818d0066002a0e5c33b08ea0194117800a80371134223801a834b07cc0d241c9849607ea02cc283049601620d2c00504b905d61128174823f0ffc08f419b87d20fcc37040cb87d2032a0c6c457022e11d4395415f858a290a0a8c20f02a1009e170802682a3082c3254027804e0634055407b87d201ea02dc2e100b5051e1fa83f10ccd03b638f80ec821b10143a840e78e620adc38e40b785720aec38b4003890e11ec24280e7000500de05b8037005503b638783510e21039e18c81b881ab11ec1c3820c81970fcc35f400d801a08f436b408d88c60d0a006c08d034a0034354846308d615ec28085790a1603b41198648811b069400686a908c611ac2bd8501000a019c119866302a21822033c62702a61bfa010c60902a6195a006c00d034a118c354821d059a298c319400d834a118c235857b0a02003410286a8801b0694135846308d615ec28081cb0b0a0564287826f001a0ffc01087190d5204a40a3817708fe023413286e103921c6a010c3f308c609f4231846b0af614e40d286a904620084019c2b7048100360d2826b08c611ac2bd85010396003438c80330d520f9c390846308d616140ac857b0a1e09bc10e8129019605dc086808d04e900ce0d2800d0e32118c235857b0a02072c033400d84d6069413d846308d615ec28081cb03361aa41fb85f30bea11fc1f3846308d616140ac857b0a8a143c280826f02520d1406a80d902ee023437981d304c60d7408680e7056a0c040af800d0476275c019427d80160cea13dc1a508c611ac2bd850103961aa40a3c463028d019e35487210462019c23c827584c6074c3704147828e05740e9808084d70694385426586ba039c1cd809483470ca406981a284bf05dc09441c987fe117c0e441d187fa0a9404d41cb83a21aa20d2c47507d20cfa076c0ed0466097a0cdc19b0e6503f61f480fc81db118c0b881cb034a03b20e4c49d039108f623a823c84c71cfc007871a839311f40e4407f84d601fa0f4c42503d1005e1d1801684c3117417940f586e603d20f4c47f03d1005623c801484bf09cc321425d82ba0a220cdc3f70e31064e06b819a804300842178192846b0fcc11a425987d20fcc392410b86be042a0f5c1e7009207aa12ac4750ea900de1b0803684a709bc0f6c087071204b20d1c3890345025e13781ec8003000404b4037800200da0ecc00103b10946000825e81530004054419580020652015c001005506360c68560840b0d1406981e481ff0a4c0d78205003100860cb84290675003e15e80ff084e10a4010800e81970eb406541a384de021c057812f05ae068a0f6c401010e07b2120c4750e25072613481c883ab09040b7418b84d20b1a07fc3f703a901561548054812f025c07f405580aa0cb44f340498092062a126c45d01ae0582123c26500ed05f60be89d8818f031c1ab424587e6162a11fc3a103c108f61f4828882470fc4091423988ae0bcc33f401b889e006a09ac21f02fe04d2048c0d7012108d61f4871884530fa411486a884570fa435442298c3e035c372422782a218ca110c73502a618c20b2c3ef02c904d61f58134803b117400e406788ee019a0eac2bd03a9086600280cf8802033a0cec3ab07ad05d60ce8174838b034c0e2421787ea044a106c45f044106ee06b81ba84131d6c202875c84030e141fe82ef062d042e1c9810a8037006c12341fb8506088c122412382fe117408a811b024a053c091817883eb0fdc1f6875483d310b44b7407d87e201f20f1c425051107861ff809481bb03740f240a1880202820efc31f059e07a20ecc0c7145906d60ec8216829705ec352410b870e042a047c45f011d02a61ca82e30151024e200897480e30fd4153406f80e201bc111826280db0994049405f88ea0bd2009c78500262322011c2d51151004e16988b680231104249802300e20044036814b00be004a0b1c0b5016621aa0adc15b02c606d20edc3db1119048e21a81b4803f048c00f41d788be0f6a0d8c11102a9068610f81b10341011e1ed8046811b09cc4b48293035e02320eac28704e903d617080f512bd01f60bf807c81f70ffc07d40ff81fe00aa04dc3fd0135016e23a805a839b05ec0be86a282df05bc07c407d839a109c03e41cd83c611aa073c45d01cd06de13480c90882024c03880cf0802263a070c3f301c1069e06b8344833f)))) (q (q (ReplayFast.packedGroup 6 0x15ec287850100fa1c1c3528a4d006e09c40c586f4808325ac2bd807d04aa01ba01fc2b701bd00f601f86d080770ffc1338223030606f413c812102bd00c601d80310ead00ee23a873908b6000c31a83e90d56046c0a781c9034e1b62018c6ab07d611d4072817f006100e622e8074806f040c525817700d500460088218806b004406d403185861d72016c03d022d00960b280248053098437a4025816e0094011c02300fa0882012c02300fa1b444b5857b0a02009439a81e504a600dc06980071496044437a402581be25ac2bd85390a02118c007872302ee0d0408086f501a6074c39a81fd000d008e03e86a4803f09a40784017869e037a009c24b01ed00460098017018a0114009813312fa010c077848f0022124c0f7849108be122c40b80cf0f3a04c400f401788be0f6c00b801111aa21c420b88c8802f005c0778012802f004c248845f091e037c4468017110a008c43f83cb10fa0a7c1b7831111120e5c02f4023910a037c167887c802f031412140138026117c00b802307b61e12011c45f03520f6c41f40178022117c1ed88708027004422f801307ae0b143c288710062004422f8493091e05a401240138052005c01a845f007200b40c48029077e005c00983cd0076008c458403b882e06ac41440398052005c1e783d11192105c46a402d8052005c01680358f0a0f343c484170efd00b60148017005a22c445b83cd082e22ea016c017005a0f34009c01301bd00b60e38029077e005c22f8023005a22ac0ef852913f600ec0d587ad009220a2016c4170051008e00881631196008c4514029877e005c0088493091e21c44358773079e0f3405a886510ee0b4c014802d03ce21640ea885d0fb2080c0a1805510c100b6008801710e20f3c432886b0052204c22f80628053004422f808f00920624430802d0f32071c0634017802e075c3c24017802e075c0144017802e0292018c1ab104d00a600881ab10e100960f58188802f037c0eb809d03ae004422f83330f0a21c401480bb06de233c3f6801707a206a441f4017828a004443880b3009e124421f843b0926122c24788d507a607dc197801700a600944c2803880470cb401a40178096023a008c1d70022008c125888c8023117c082807d0d4a1b4412f8023002200c407d810500fa117c368846f0afa15ec280850f002e06543528735034e18c421f800f012e05bc02380f5067a028200bc45f0d4a1cd40d386310922122c22a810b00da053437a81291496044c0bb80d3002e0102082c45f03b6117c3ab86ab02fe008c018821108820a5405281b5048e1bf409a875c814b117c1ed88268063041401886ab0db219bc10e80a50eb900c622f818902f21d7c0a384550d46199c01886ce820b117c05bc07d016d00fe09486a4804708dc01f845f01be0f6c46480230f0903d621f843b03b203d207dc45f07ae03ec207820911a903ee20788d501f61d6422f807d021903ee202845f00fa1d52074c111000d0396092829c81bf1c5411e871281bb04441c3807f0151026e22b811708fe11d400e86a8812705dc08b822b0206066a037c4570082045a034c00b012603ea000c09b0742088c037847d08be01a400040b981ba25aa051c3f50171026e0c1809a813f25ac2bd84570102045a034c1850146002a02ac06900a9014e03480e8800f1d2c4b5857b0aae001c3a0869f02fe0b0c3a440078e9625ac2bd8501000e014c0bb81710d3d014e003874b12d615ec280800b0d3e08cc02940078e961a7c003862f02a61cba003c74b01be002c003874512d6160425880030cc227e404f40df8e9625ac2bd85010d3e05dc08186ef000e1d1436681c90e0a083c3a5896b0b0213cc0d6818f0d9a15ec28081030dde088c230816a800f1b341df874b12d615ec280800701ca1a7c005872f02a618bc00186610392037a003c7050d3e083c3a5896b0b0a05642c084f30af614045268139000e05dc0bd800b00a71984397800302a618ba003c1ad0206056c0ff8281000e014a072c1770e9625ac2bd85010d3e040c0e486ee81bf046437740bf855e0acc1ea409383f20f5a036c26d050a0424049812b025a06dc05f806c80d7034c00b40698bfa17fc03484af0ac901a623a85ff08ae01ac03483e903ba109c23640dd8af6115c16c40d5823609dc0a7821f037e05ec32240d180f60414001822c819f1eec3de849a818f059c01d404982d2012205cc17b0029006e222843f003502be16b80e0814f117410b817b017100de29c8545006d02763c288b705a222a2049c285039d018e0be814b0cd101861c88060806f0d740d14017871209bc0438017012d00ce031803700660fc406a406382fa00de0b98033042a0f6c4398199051100ce0c4815102f2037a012c7cd0f96126a00bc12f035e041a004c27301fd000e22f826f010e00240f281ed01a2005c06780930066052409f8025014e000c07280dc803309440f04017893a002604380090302079413781ed01a200ac10081850306005c1da845f015e09bc0f681e501a2018c19883d9018e006408e8357013a096c01b411d88fa04744cb4009830209bc1ff81e503da034400482510129005e00b818180e602ba08fc45d08f20fcc122811b1406047a07fc1e501a6292c27f85011406146c07f81b2823f053c08f417982f207340bf863a82f30734333416583a2) (q (ReplayFast.packedGroup 5 0x184028400b80221274018801e800f000c00f800d08ea11740038037007a00d4170803f01c1001e003826908fa01ac24e820c800f002c074806b000e01fc036806f0151002e005800308ce018c02a840f0099002e0ba802702420554001801f003a002c01e40278006009c031805f06aa007c01e8035007e03e40154027877e009c09082c500b101361aa805f077e0f644b14027803e000c01e8027003500ae170804d12be01f419e80be801706bc079805a800f01ac074807b0016001c039844d05620ffc015809480f703a4035807a810f0574020805300e1021600680d700450206000817f001901461ae805080fb0dcc0dc40078186001a03dc0c1000d01d605e800680bb0174003406f8722001a036c393000d01ae1c3800680d30d7c003402d843e08740164067821e001a000c0010ead00c6000803080cb000406a406380021d6a030c0010161017e00080ec80ab00041044053800204da027c0010281012e000807a80930004300404780021b02022c0010c15010e000865880830004386403d80021cb201dc0010df900de000874e806b000439c403380021912016c0010d6900a600086e6804b00043104023800218d2010c1130b1626345018036803f00043ae401d8002034200dc0010db1003e000866e801b0004355400b810a001a000c00d0002007c11e802502ee07c4354846b0af6140400e8129037e1b1406580d70006185a000c0010392003a000c001001a25ac2bd802302ba140422b802d01fa1b940818177047e003c005800c80030034007896b0af60004011815d0a02115c04481170452040c08c8177004208fc005c0690496006a000c00f049625ac2bd800d08ae00a40408001006a00cc040800a806b003c0068005007603ac0c34001801a00d40008004806b037c040800712d615ec29c8501001a115c01a8177019a00cc0fe800302ad00d60b2800c8053003c00681b102ba25ac2bd8457005200ce1038116805306c40ae800b92d615ec28084570006024c0054023845608e2007c00d093a007c1ff8023001e25ac2bd8457013e045c1c2803502b9008e00f800d045600a41f4802300cd00a61f4874d07d2003400f822700470fcc1f480030e55008622b80fd0041007e4b5857b0a02115c103801e801f25ac007857a803f045c21884750cda0924032400f801605dc04d400d8046003403e8042801b01f43aa83e90d4a0034007896b036200a42bd400f870e01f4352800d0da20234237857b0a02143c0078087006e1bd4088801f0066095a007c07d001e05dc01e403380c20372006c033008201f40068043800e1d541f480b8801b00344b5858502b2) (ReplayFast.packedGroup 4 0x64401d400980720012000c0310012002c0208035007a116c000800f003e013c0388271003200ec1348223002100660178001807200ec00680e301a600540bb826f003a057422d82450a860124098812b010603cc00f816d00ce04d400c8000801702640058031008a00840064045801600be007801f005e0032005c00b0075008623c80208013002c006800908ba021c00740098082014c01d800d003a002402280ff008d0116137801d023d00261378009023e00f201fc0a30089009e23c858b1406044c29d8115024e009c01f80e7027a06ec070830d032e04ec056838b01b20b5c16d838f06b6153402e89fb01e6068403c401b801a00e40e4845d0036012c026823f0001013602781228097007c07e85610156018a01cc0390096013c00f80390002116408a8125073a015c0064039801a001c011804f006a00c41268177047e010402a803880630fa400f4005800a003c006804f014e00ae04280348053087400d4025804a035c0144027807e070200ec389007a0fcc01a806b08b601041c4803d08ee005c0454011819201dc07980e9035e016a005c005000f002c01e8037000e000422c8011003a01ac027806900ea0184057401d801600dc00f803d05c2001c0008477007a116403080e0802303a4079800b000e000400f803d006a))) (q (ReplayFast.packedGroup 2 0x2400380a3008500260038003001200fa003c24f000600ac00740038016001c01d800b08ba00c400a8081000600d401b803d002e009c00f400f80620574000816104ee05dc040821b005a08fc0ba80128017001400780a30075002623c8031012100060188001006a0024006845b003e11d408d814f0046) (q (ReplayFast.packedGroup 1 0xc012800e80031174018804f0236053c00081c900520014001802b038605dc00d4009838e001c001845d00620024012815d00c900260e38004800f) (ReplayFast.packedGroup 0 0x1a002400380010066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21341 : (runProg 6 (evenMask 217) (s21341,get4 s21341 0) p21341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s21341 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6264 u98 98),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1148 7),(R u126 Z2818 126),(R (R (R Z4732 u63 63) u124 124) u127 127)⟩,⟨⟨Z288,(R Z6544 u28 28),Z288,Z288⟩,(R Z1579 u63 63),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5355 u90 90) u100 100)⟩,⟨⟨Z621,(R (R Z6861 u52 52) u98 98),Z621,Z621⟩,Z1930,Z3564,(R (R (R Z5616 u63 63) u106 106) u127 127)⟩,⟨Z882,Z2346,Z3862,Z6012⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6380,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u57 Z1248 57),(R u57 Z2935 57),(R Z4977 u124 124)⟩,⟨⟨(R u71 Z326 71),(R Z6604 u98 98),(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1656 u80 80),Z3319,(R (R (R Z5401 u90 90) u112 112) u124 124)⟩,⟨⟨(R u16 Z654 16),(R Z7009 u98 98),(R u16 Z654 16),(R u16 Z654 16)⟩,(R u7 Z1986 7),Z3620,(R Z5739 u117 117)⟩,⟨(R (R Z966 u84 84) u87 87),(R u121 Z2535 121),(R Z4060 u90 90),Z6068⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6448,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1372,(R u121 Z2953 121),Z5222⟩,⟨⟨(R u71 Z364 71),Z6664,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1765,Z3376,(R Z5462 u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z7520 u52 52),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2022 71),Z3715,(R (R Z5827 u63 63) u127 127)⟩,⟨(R (R Z1073 u87 87) u117 117),Z2630,(R (R Z4276 u90 90) u106 106),(R Z6140 u98 98)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6502 u98 98),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1497,(R u57 Z3020 57),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z6756 u75 75) u98 98),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1879,Z3443,(R Z5538 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z7810 u52 52) u98 98),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 (R u107 Z2123 107) 121),Z3786,Z5902⟩,⟨Z1119,Z2735,(R (R Z4420 u63 63) u127 127),(R Z6200 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6284,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z1193 20),Z2837,(R Z4933 u117 117)⟩,⟨⟨Z294,(R Z6558 u28 28),Z294,Z294⟩,(R (R Z1603 u87 87) u127 127),(R u126 Z3199 126),(R (R Z5366 u90 90) u112 112)⟩,⟨⟨Z628,(R Z6876 u52 52),Z628,Z628⟩,(R Z1948 u46 46),Z3570,(R (R Z5648 u117 117) u124 124)⟩,⟨(R (R Z912 u84 84) u90 90),(R u126 Z2394 126),Z3868,Z6026⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6398,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1279 121),(R u57 Z2940 57),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z6622 u52 52) u98 98),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,(R u1 Z1663 1),Z3323,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127)⟩,⟨⟨(R Z700 u80 80),Z7055,(R Z700 u80 80),(R Z700 u80 80)⟩,(R u7 Z1993 7),Z3644,(R (R Z5748 u117 117) u124 124)⟩,⟨(R u20 Z976 20),(R u121 Z2548 121),Z4092,Z6084⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6460,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1393 u75 75),(R u121 Z2959 121),(R Z5243 u117 117)⟩,⟨⟨Z387,(R Z6682 u52 52),Z387,Z387⟩,(R Z1791 u43 43),Z3385,Z5483⟩,⟨⟨(R u71 Z745 71),(R Z7607 u98 98),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2035,Z3738,(R (R (R Z5834 u63 63) u117 117) u127 127)⟩,⟨Z1077,Z2644,Z4316,Z6160⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6512,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u126 Z1536 126),(R u121 (R u107 Z3060 107) 121),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R Z519 u43 43),Z6774,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1894,Z3470,(R (R (R Z5550 u63 63) u106 106) u127 127)⟩,⟨(R u65 Z840 65),(R (R Z2159 u44 44) u46 46),Z3820,(R Z5964 u75 75)⟩,⟨Z1125,(R u62 (R u56 Z2774 56) 62),(R Z4540 u117 117),(R Z6216 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6356,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1222,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z4952⟩,⟨⟨Z298,(R Z6572 u98 98),Z298,Z298⟩,(R u16 Z1614 16),(R u126 Z3205 126),(R (R (R Z5375 u90 90) u106 106) u112 112)⟩,⟨⟨Z635,(R Z6891 u28 28),Z635,Z635⟩,(R Z1971 u98 98),Z3609,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩,⟨(R u20 Z919 20),(R u107 Z2438 107),Z3876,Z6040⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6412 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1312 u28 28),(R u57 Z2944 57),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z6634,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,(R u65 Z1703 65),Z3335,Z5426⟩,⟨⟨(R Z704 u80 80),(R Z7147 u98 98),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u71 Z2007 71),Z3663,(R (R Z5768 u106 106) u112 112)⟩,⟨Z1032,(R Z2582 u52 52),(R Z4192 u90 90),(R Z6104 u75 75)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6476,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1461,(R u121 Z2963 121),(R Z5258 u106 106)⟩,⟨⟨(R u65 Z418 65),(R Z6704 u52 52),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1822,Z3412,(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R u16 Z774 16),(R Z7707 u98 98),(R u16 Z774 16),(R u16 Z774 16)⟩,(R u56 Z2044 56),Z3756,(R (R Z5856 u63 63) u127 127)⟩,⟨Z1088,Z2658,(R Z4356 u117 117),(R Z6172 u75 75)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6526 u52 52),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1553,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z5315 u90 90) u100 100)⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),Z6822,(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,Z1919,Z3503,(R (R (R Z5571 u63 63) u112 112) u127 127)⟩,⟨(R u65 Z851 65),(R u107 (R Z2241 u75 75) 107),Z3830,Z5984⟩,⟨(R u7 Z1132 7),(R u62 (R u56 Z2783 56) 62),(R (R (R Z4670 u63 63) u112 112) u127 127),(R Z6232 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6364 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u71 Z319 71),Z6592,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1643,(R u126 Z3209 126),(R Z5392 u90 90)⟩,⟨⟨Z650,Z6919,Z650,Z650⟩,(R Z1976 u98 98),Z3614,(R (R Z5713 u106 106) u117 117)⟩,⟨Z930,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3881,Z6058⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6428,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1358,(R u57 Z2948 57),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z6648 u52 52),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,Z1724,Z3355,(R (R Z5442 u63 63) u127 127)⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z7267 u75 75) u98 98),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,(R u71 Z2016 71),Z3708,(R (R (R (R Z5788 u63 63) u106 106) u124 124) u127 127)⟩,⟨Z1047,Z2608,Z4224,Z6128⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6494 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1487,(R u62 (R u57 Z2970 57) 62),(R (R Z5275 u106 106) u124 124)⟩,⟨⟨Z460,(R Z6723 u98 98),Z460,Z460⟩,Z1873,Z3427,(R (R (R Z5508 u63 63) u124 124) u127 127)⟩,⟨⟨Z811,(R Z7769 u98 98),Z811,Z811⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3778,(R (R (R Z5865 u63 63) u117 117) u127 127)⟩,⟨Z1103,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z4400,(R Z6190 u75 75)⟩⟩,⟨⟨⟨Z268,Z6532,Z268,Z268⟩,Z1564,(R u62 (R u57 Z3131 57) 62),(R (R Z5320 u90 90) u112 112)⟩,⟨⟨Z609,Z6834,Z609,Z609⟩,(R Z1923 u117 117),Z3522,(R (R Z5580 u63 63) u127 127)⟩,⟨(R u20 Z868 20),(R Z2316 u46 46),Z3858,Z5996⟩,⟨(R u7 Z1141 7),(R u62 Z2790 62),(R (R (R Z4717 u63 63) u117 117) u127 127),Z6252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6268,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1149 7),Z2825,(R Z4921 u90 90)⟩,⟨⟨Z290,(R Z6548 u28 28),Z290,Z290⟩,Z1580,(R u126 Z3195 126),(R (R (R Z5356 u90 90) u100 100) u112 112)⟩,⟨⟨Z623,Z6864,Z623,Z623⟩,Z1931,Z3566,(R Z5625 u112 112)⟩,⟨Z897,Z2347,Z3863,Z6020⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6384,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u121 Z1274 121),(R u57 Z2936 57),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u71 Z327 71),(R Z6610 u98 98),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1657 u80 80),Z3320,(R (R Z5406 u90 90) u124 124)⟩,⟨⟨(R u16 Z663 16),(R Z7011 u98 98),(R u16 Z663 16),(R u16 Z663 16)⟩,(R u7 Z1987 7),Z3632,(R (R Z5742 u63 63) u127 127)⟩,⟨(R (R Z968 u84 84) u87 87),(R u121 Z2541 121),Z4064,(R Z6072 u98 98)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6452,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1389,(R u121 Z2954 121),(R Z5231 u117 117)⟩,⟨⟨(R u71 Z366 71),(R Z6668 u52 52),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1787 u43 43),Z3380,(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z7547,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2023 71),Z3733,(R Z5828 u117 117)⟩,⟨(R Z1074 u117 117),Z2632,(R Z4284 u90 90),Z6144⟩⟩,⟨⟨⟨Z194,(R Z6504 u98 98),Z194,Z194⟩,Z1498,(R u57 Z3022 57),(R (R Z5294 u112 112) u117 117)⟩,⟨⟨(R Z514 u12 12),(R Z6757 u75 75),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1885,Z3445,(R (R Z5541 u63 63) u127 127)⟩,⟨⟨(R u1 Z825 1),(R Z7848 u52 52),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u121 (R u107 Z2125 107) 121),Z3803,Z5910⟩,⟨Z1121,Z2740,(R (R (R Z4510 u63 63) u100 100) u127 127),(R (R Z6204 u75 75) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6288 u52 52),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u56 (R u20 Z1195 20) 56),(R Z2851 u63 63),(R Z4935 u124 124)⟩,⟨⟨Z295,(R Z6560 u28 28),Z295,Z295⟩,(R (R Z1604 u87 87) u127 127),(R u126 Z3200 126),(R (R Z5369 u90 90) u117 117)⟩,⟨⟨Z629,Z6877,Z629,Z629⟩,(R Z1949 u46 46),Z3572,(R (R (R Z5649 u63 63) u117 117) u127 127)⟩,⟨(R (R Z914 u84 84) u90 90),Z2401,Z3873,Z6028⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6400,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1280 121),(R u57 Z2941 57),(R Z5008 u117 117)⟩,⟨⟨(R u7 Z335 7),(R Z6626 u98 98),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u1 Z1666 1),Z3324,(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127)⟩,⟨⟨(R Z701 u80 80),Z7056,(R Z701 u80 80),(R Z701 u80 80)⟩,(R u7 Z1995 7),Z3645,(R (R (R Z5749 u63 63) u117 117) u127 127)⟩,⟨(R u20 Z982 20),Z2560,(R Z4094 u112 112),Z6092⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6464 u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u76 Z1426 76),(R u121 Z2960 121),(R Z5245 u124 124)⟩,⟨⟨(R u1 Z389 1),Z6686,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u107 Z1808 107),Z3386,(R Z5484 u117 117)⟩,⟨⟨(R u71 Z746 71),Z7613,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u56 Z2036 56),Z3739,(R (R (R Z5837 u63 63) u124 124) u127 127)⟩,⟨Z1079,Z2645,Z4328,(R Z6162 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6514,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u126 Z1541 126),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z5308 u117 117) u124 124)⟩,⟨⟨(R u76 Z586 76),(R Z6810 u98 98),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1895,Z3471,Z5561⟩,⟨(R u65 Z843 65),(R (R Z2162 u44 44) u46 46),Z3823,Z5968⟩,⟨Z1126,(R u62 Z2777 62),(R Z4636 u117 117),(R Z6224 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6358,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1229 u84 84) u87 87),(R (R (R Z2876 u87 87) u120 120) u127 127),Z4955⟩,⟨⟨(R u7 Z316 7),Z6576,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z3206 126),(R (R (R Z5380 u90 90) u106 106) u124 124)⟩,⟨⟨Z646,Z6892,Z646,Z646⟩,(R Z1972 u98 98),Z3610,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127)⟩,⟨(R u20 Z922 20),(R u107 Z2440 107),Z3877,Z6048⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6416,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1314 u28 28) u30 30),(R u57 Z2945 57),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩,⟨⟨(R u7 Z340 7),Z6636,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1704 65),Z3337,(R Z5427 u117 117)⟩,⟨⟨Z705,Z7153,Z705,Z705⟩,(R u71 Z2010 71),Z3666,(R (R Z5775 u106 106) u117 117)⟩,⟨Z1038,Z2585,Z4196,Z6108⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6484,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1469 u30 30),(R u121 Z2964 121),(R Z5264 u117 117)⟩,⟨⟨Z440,Z6708,Z440,Z440⟩,Z1825,Z3422,(R Z5499 u117 117)⟩,⟨⟨(R u16 (R Z779 u12 12) 16),Z7713,(R u16 (R Z779 u12 12) 16),(R u16 (R Z779 u12 12) 16)⟩,(R u56 Z2047 56),Z3762,(R (R Z5858 u117 117) u124 124)⟩,⟨Z1095,Z2661,(R (R Z4368 u63 63) u127 127),(R Z6180 u75 75)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6527 u52 52),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1554,Z3124,(R Z5316 u90 90)⟩,⟨⟨Z599,Z6824,Z599,Z599⟩,(R Z1920 u117 117),Z3512,(R Z5573 u117 117)⟩,⟨(R u65 Z853 65),Z2295,Z3833,Z5986⟩,⟨(R u7 Z1135 7),(R u62 (R u56 Z2786 56) 62),(R Z4677 u117 117),Z6240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6368,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1235,(R (R u56 (R Z2900 u52 52) 56) u64 64),Z4968⟩,⟨⟨(R u71 Z320 71),(R Z6596 u52 52),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1650,(R u126 Z3210 126),(R (R Z5393 u90 90) u117 117)⟩,⟨⟨Z651,Z6920,Z651,Z651⟩,Z1977,Z3615,(R Z5728 u117 117)⟩,⟨Z943,Z2507,Z3923,Z6060⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6432,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1360,(R u121 Z2949 121),(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R u7 Z344 7),Z6650,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1726,Z3372,(R (R (R Z5453 u63 63) u100 100) u127 127)⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z7273 u75 75),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,(R u71 Z2018 71),Z3710,(R (R Z5819 u112 112) u117 117)⟩,⟨Z1049,(R Z2611 u98 98),(R Z4240 u117 117),(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6496 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1490,(R u62 (R u57 Z2971 57) 62),(R (R (R Z5276 u63 63) u106 106) u127 127)⟩,⟨⟨(R Z462 u12 12),Z6724,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1874,Z3428,Z5513⟩,⟨⟨(R u1 Z814 1),(R Z7771 u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2083,Z3780,(R (R (R Z5868 u63 63) u124 124) u127 127)⟩,⟨Z1105,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z4408 u117 117),(R Z6192 u75 75)⟩⟩,⟨⟨⟨Z269,(R Z6536 u28 28),Z269,Z269⟩,Z1574,(R u126 (R u121 Z3156 121) 126),(R (R Z5323 u90 90) u117 117)⟩,⟨⟨Z615,(R Z6843 u28 28),Z615,Z615⟩,Z1924,Z3531,(R (R (R Z5583 u63 63) u117 117) u127 127)⟩,⟨(R u20 Z875 20),(R Z2320 u46 46),Z3859,Z6004⟩,⟨(R u7 Z1143 7),(R u62 Z2792 62),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z6255 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z6272,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1182,(R u56 Z2826 56),Z4929⟩,⟨⟨Z291,(R Z6550 u28 28),Z291,Z291⟩,Z1582,(R u126 Z3197 126),(R (R (R Z5361 u90 90) u100 100) u124 124)⟩,⟨⟨Z625,(R Z6867 u52 52),Z625,Z625⟩,Z1937,Z3568,(R (R Z5631 u63 63) u127 127)⟩,⟨Z909,(R u126 Z2382 126),Z3864,(R Z6022 u52 52)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6392,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1276 121),(R u57 Z2938 57),Z4983⟩,⟨⟨(R u71 Z329 71),(R Z6612 u98 98),(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1658 u80 80),Z3321,(R (R (R Z5407 u63 63) u90 90) u127 127)⟩,⟨⟨Z683,Z7017,Z683,Z683⟩,(R u7 Z1990 7),Z3635,(R Z5743 u117 117)⟩,⟨(R u20 Z971 20),(R u121 Z2542 121),Z4068,Z6076⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6455 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1390 u75 75),(R u121 Z2955 121),(R Z5233 u124 124)⟩,⟨⟨(R u71 Z367 71),Z6672,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1788,Z3382,(R (R Z5469 u106 106) u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z7578 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2024,Z3735,(R (R Z5831 u63 63) u127 127)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z2635 u52 52),(R (R Z4300 u90 90) u117 117),Z6148⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6506,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u126 Z1530 126),(R u57 Z3033 57),(R (R (R Z5297 u63 63) u112 112) u127 127)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z6759 u75 75),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,Z1888,Z3446,(R (R Z5547 u106 106) u117 117)⟩,⟨(R u1 Z828 1),(R u121 Z2128 121),Z3805,Z5956⟩,⟨Z1123,Z2744,(R Z4516 u106 106),(R Z6208 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6292,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u56 Z1197 56),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z296,(R (R Z6562 u28 28) u52 52),Z296,Z296⟩,(R (R Z1605 u87 87) u127 127),(R u126 Z3203 126),(R (R Z5371 u90 90) u124 124)⟩,⟨⟨Z631,(R Z6884 u75 75),Z631,Z631⟩,(R Z1950 u46 46),Z3589,(R (R (R Z5652 u63 63) u124 124) u127 127)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2425 u63 63),Z3874,Z6032⟩⟩,⟨⟨⟨Z35,Z6404,Z35,Z35⟩,(R (R Z1310 u28 28) u30 30),(R u57 Z2942 57),(R Z5032 u117 117)⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z6628 u98 98),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,(R u1 Z1672 1),Z3328,Z5420⟩,⟨⟨(R Z702 u80 80),(R Z7058 u28 28),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u7 Z1996 7),Z3647,(R (R (R Z5752 u63 63) u124 124) u127 127)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z2579,(R Z4108 u117 117),Z6098⟩⟩,⟨⟨⟨Z88,Z6468,Z88,Z88⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R u121 Z2961 121),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u1 Z392 1),Z6688,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1814 u100 100),Z3388,(R (R Z5487 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z7688 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2041,Z3752,(R (R (R (R Z5849 u63 63) u112 112) u117 117) u127 127)⟩,⟨Z1082,Z2646,(R Z4332 u106 106),(R Z6164 u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6516,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u126 Z1542 126),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z5309 u63 63) u117 117) u127 127)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z6811,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,Z1897,Z3472,(R Z5562 u117 117)⟩,⟨(R u65 Z845 65),(R u108 (R u107 Z2216 107) 108),Z3828,Z5976⟩,⟨Z1127,(R u62 Z2780 62),(R (R Z4646 u63 63) u127 127),(R (R Z6226 u52 52) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6360,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z2877 u87 87) u117 117) u127 127),Z4958⟩,⟨⟨(R u7 Z317 7),Z6580,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1637,(R u126 Z3207 126),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127)⟩,⟨⟨Z647,Z6895,Z647,Z647⟩,Z1974,Z3611,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127)⟩,⟨(R u20 Z926 20),(R (R Z2451 u112 112) u127 127),Z3878,Z6052⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6420 u98 98),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1341,(R u57 Z2946 57),(R (R (R Z5056 u63 63) u124 124) u127 127)⟩,⟨⟨(R u7 Z341 7),Z6644,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1717,Z3341,(R Z5429 u124 124)⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z7238 u28 28) u75 75),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,(R u71 Z2012 71),Z3675,(R (R (R Z5778 u63 63) u106 106) u127 127)⟩,⟨Z1044,Z2590,Z4200,Z6120⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6488 u52 52),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1470 u30 30),Z2965,(R Z5266 u124 124)⟩,⟨⟨Z450,(R Z6710 u52 52),Z450,Z450⟩,Z1831,Z3424,(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R u16 (R Z780 u12 12) 16),(R (R Z7743 u28 28) u98 98),(R u16 (R Z780 u12 12) 16),(R u16 (R Z780 u12 12) 16)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3763,(R (R (R Z5859 u63 63) u117 117) u127 127)⟩,⟨(R Z1098 u30 30),Z2665,Z4380,(R Z6184 u75 75)⟩⟩,⟨⟨⟨Z247,(R Z6528 u52 52),Z247,Z247⟩,Z1555,(R u62 (R u57 Z3129 57) 62),(R (R Z5317 u90 90) u106 106)⟩,⟨⟨Z605,(R Z6831 u98 98),Z605,Z605⟩,(R Z1921 u117 117),Z3519,(R (R Z5576 u63 63) u127 127)⟩,⟨Z859,Z2310,Z3835,Z5988⟩,⟨(R u7 Z1137 7),(R u62 (R u56 Z2787 56) 62),(R Z4679 u117 117),Z6244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6372 u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1239 57),(R (R u56 Z2902 56) u64 64),Z4971⟩,⟨⟨(R u71 Z322 71),Z6600,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1653 u80 80),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z5395 u90 90) u124 124)⟩,⟨⟨Z652,Z6923,Z652,Z652⟩,(R u7 Z1981 7),Z3616,(R Z5732 u112 112)⟩,⟨Z958,(R u57 Z2512 57),(R Z3947 u112 112),(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6440,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1363 u28 28),(R u121 Z2950 121),(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z361 71),Z6652,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1729,Z3373,Z5459⟩,⟨⟨(R u7 Z716 7),(R Z7370 u98 98),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2019 71),Z3712,(R (R (R Z5822 u63 63) u112 112) u127 127)⟩,⟨Z1054,(R Z2612 u98 98),(R Z4260 u90 90),(R Z6132 u28 28)⟩⟩,⟨⟨⟨Z141,Z6498,Z141,Z141⟩,Z1495,(R u62 (R u57 Z2972 57) 62),Z5287⟩,⟨⟨(R u76 Z467 76),Z6726,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1876,Z3430,(R Z5517 u117 117)⟩,⟨⟨(R u1 Z817 1),Z7777,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 Z2089 57),Z3782,(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127)⟩,⟨Z1108,Z2722,(R Z4416 u124 124),(R (R Z6195 u28 28) u75 75)⟩⟩,⟨⟨⟨Z270,(R (R Z6538 u28 28) u98 98),Z270,Z270⟩,(R Z1577 u63 63),(R u126 (R u121 Z3157 121) 126),(R (R (R Z5326 u63 63) u90 90) u127 127)⟩,⟨⟨Z618,Z6851,Z618,Z618⟩,Z1925,Z3534,(R (R (R Z5586 u63 63) u124 124) u127 127)⟩,⟨(R u20 Z877 20),Z2344,Z3860,Z6008⟩,⟨(R u7 Z1145 7),(R u126 Z2815 126),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z6256 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6276,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u20 Z1187 20),(R u56 Z2828 56),Z4931⟩,⟨⟨Z293,(R Z6552 u28 28),Z293,Z293⟩,(R (R Z1601 u87 87) u127 127),(R u126 Z3198 126),(R Z5365 u90 90)⟩,⟨⟨Z626,Z6875,Z626,Z626⟩,(R Z1945 u46 46),Z3569,(R (R Z5642 u63 63) u127 127)⟩,⟨(R (R Z911 u84 84) u90 90),(R u126 Z2384 126),Z3866,(R Z6024 u52 52)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6394 u52 52),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1277 121),(R u57 Z2939 57),(R Z4987 u117 117)⟩,⟨⟨(R u71 Z331 71),(R Z6620 u98 98),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1659,Z3322,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨⟨(R Z699 u80 80),(R Z7037 u75 75),(R Z699 u80 80),(R Z699 u80 80)⟩,(R u7 Z1992 7),Z3642,(R (R Z5746 u63 63) u127 127)⟩,⟨(R u20 Z973 20),(R u121 Z2547 121),(R Z4082 u106 106),Z6080⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6456 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1391 u75 75),(R u121 Z2958 121),Z5241⟩,⟨⟨(R u71 Z370 71),Z6680,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1790 u43 43),Z3384,(R (R (R Z5472 u63 63) u106 106) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z7605 u98 98),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2030,Z3737,(R (R Z5833 u117 117) u124 124)⟩,⟨Z1076,Z2640,Z4313,Z6152⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6508,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u126 Z1535 126),(R u121 (R u107 Z3058 107) 121),(R Z5301 u124 124)⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6772,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,Z1893,Z3469,(R (R Z5549 u106 106) u124 124)⟩,⟨(R u1 Z830 1),(R (R Z2157 u44 44) u46 46),Z3806,Z5960⟩,⟨Z1124,Z2772,Z4524,(R Z6212 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6352,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u56 (R u20 Z1200 20) 56),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z4946 u90 90)⟩,⟨⟨Z297,(R Z6568 u28 28),Z297,Z297⟩,Z1606,(R u126 Z3204 126),(R (R (R Z5372 u63 63) u90 90) u127 127)⟩,⟨⟨Z632,Z6889,Z632,Z632⟩,Z1954,Z3591,(R (R Z5661 u100 100) u124 124)⟩,⟨Z917,(R (R Z2427 u43 43) u63 63),Z3875,(R Z6036 u75 75)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6408,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1311 u28 28) u30 30),(R u57 Z2943 57),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u7 Z338 7),Z6632,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1698 65),Z3333,Z5423⟩,⟨⟨Z703,Z7059,Z703,Z703⟩,(R u7 Z1997 7),Z3651,(R (R (R Z5767 u63 63) u106 106) u127 127)⟩,⟨Z1023,(R Z2581 u52 52),(R Z4114 u124 124),Z6100⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1447,(R u121 Z2962 121),(R (R (R Z5257 u63 63) u100 100) u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z6702 u52 52),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1819,Z3390,(R Z5497 u124 124)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z7705 u98 98),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,(R u56 Z2042 56),Z3754,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127)⟩,⟨Z1083,Z2649,Z4340,Z6168⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6524,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u126 Z1546 126),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z5312 u63 63) u124 124) u127 127)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z6813,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,Z1902,Z3501,(R (R Z5565 u63 63) u127 127)⟩,⟨(R u65 Z849 65),(R u108 (R u107 Z2220 107) 108),Z3829,Z5980⟩,⟨Z1128,(R u62 Z2781 62),(R (R Z4648 u63 63) u127 127),(R (R Z6228 u52 52) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6362 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1231 u84 84) u87 87) u120 120),(R u56 Z2888 56),(R Z4962 u117 117)⟩,⟨⟨(R u71 Z318 71),Z6584,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1639,(R u126 Z3208 126),(R (R Z5390 u90 90) u112 112)⟩,⟨⟨Z649,(R Z6901 u75 75),Z649,Z649⟩,(R Z1975 u98 98),Z3613,(R (R Z5710 u106 106) u112 112)⟩,⟨Z928,(R u16 Z2463 16),Z3879,Z6056⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6424,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1353,(R u57 Z2947 57),(R Z5197 u90 90)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z6646 u52 52),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,Z1723,Z3351,(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z7265 u75 75) u98 98),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,(R u71 Z2013 71),Z3677,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127)⟩,⟨Z1046,(R Z2607 u98 98),(R Z4216 u106 106),Z6124⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6492,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1472 u30 30),(R u62 (R u57 Z2966 57) 62),(R (R Z5273 u106 106) u117 117)⟩,⟨⟨Z459,(R Z6712 u52 52),Z459,Z459⟩,Z1871,Z3425,(R (R (R Z5505 u63 63) u117 117) u127 127)⟩,⟨⟨(R u16 (R Z783 u12 12) 16),(R Z7749 u28 28),(R u16 (R Z783 u12 12) 16),(R u16 (R Z783 u12 12) 16)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3776,(R (R (R Z5862 u63 63) u124 124) u127 127)⟩,⟨(R Z1102 u30 30),(R (R (R Z2714 u84 84) u120 120) u124 124),Z4392,(R Z6188 u75 75)⟩⟩,⟨⟨⟨Z259,Z6530,Z259,Z259⟩,Z1558,(R u62 (R u57 Z3130 57) 62),(R Z5319 u90 90)⟩,⟨⟨Z606,Z6832,Z606,Z606⟩,(R Z1922 u117 117),Z3521,(R Z5577 u117 117)⟩,⟨Z864,Z2313,Z3854,(R Z5992 u28 28)⟩,⟨(R u7 Z1139 7),(R u62 Z2789 62),(R (R Z4707 u63 63) u127 127),Z6248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6376,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1242 57),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z4975 u117 117)⟩,⟨⟨(R u71 Z324 71),(R Z6602 u98 98),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1655 u80 80),Z3318,(R (R (R Z5396 u63 63) u90 90) u127 127)⟩,⟨⟨(R u16 Z653 16),(R Z6972 u28 28),(R u16 Z653 16),(R u16 Z653 16)⟩,(R u7 Z1984 7),Z3619,(R (R Z5736 u112 112) u124 124)⟩,⟨(R (R Z964 u84 84) u87 87),(R u57 Z2518 57),Z4056,(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6442 u52 52),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1368,(R u121 Z2951 121),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u71 Z363 71),Z6656,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1735,Z3375,(R Z5460 u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z7372 u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2021 71),Z3713,(R Z5824 u117 117)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2613,(R Z4272 u90 90),Z6136⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6500,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1496,(R u126 (R u121 Z2996 121) 126),(R Z5288 u117 117)⟩,⟨⟨(R u76 Z477 76),Z6743,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1877,Z3441,(R (R Z5520 u63 63) u127 127)⟩,⟨⟨(R u1 Z821 1),(R Z7803 u98 98),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u121 (R u107 Z2121 107) 121),Z3783,Z5899⟩,⟨Z1114,Z2731,(R (R Z4418 u63 63) u127 127),(R (R Z6196 u28 28) u75 75)⟩⟩,⟨⟨⟨Z287,(R Z6542 u28 28),Z287,Z287⟩,(R Z1578 u63 63),(R u62 Z3181 62),(R (R (R Z5339 u63 63) u90 90) u127 127)⟩,⟨⟨Z620,(R Z6858 u98 98),Z620,Z620⟩,Z1928,Z3563,(R (R Z5613 u106 106) u117 117)⟩,⟨(R u20 Z879 20),Z2345,Z3861,Z6010⟩,⟨(R u7 Z1146 7),(R u126 Z2816 126),(R (R (R Z4731 u63 63) u124 124) u127 127),Z6260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21341 ok21341)
