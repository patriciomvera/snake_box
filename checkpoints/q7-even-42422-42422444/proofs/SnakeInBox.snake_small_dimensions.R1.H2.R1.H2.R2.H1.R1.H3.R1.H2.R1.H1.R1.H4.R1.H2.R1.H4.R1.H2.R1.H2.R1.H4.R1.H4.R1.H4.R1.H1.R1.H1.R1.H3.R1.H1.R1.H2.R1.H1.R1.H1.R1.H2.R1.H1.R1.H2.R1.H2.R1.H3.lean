import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s29323 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954846689523990552) (lf 90117) (lf 90117)) (node (lf 53330676293661) (lf 1026926275271098432) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 7231862342004387381256) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407076245678) (lf 972878686393663536) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10268844169) (lf 136349911416860) (lf 10268844169) (lf 10268844169)) (node (lf 12416589961) (lf 1117018066141347924) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 828747003226963980) (lf 6375989323) (lf 6375989323)) (lf 3162383)) (node (node (lf 5570207763) (lf 1008900882047959084) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 1103490769752735756) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332425) (lf 7969849205141493235732) (lf 53332287332425) (lf 53332287332425)) (lf 774702701744422923)) (node (node (lf 119307280507029) (lf 8043645207327418089526) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288703129) (lf 1103500668712976446) (lf 106115288703129) (lf 106115288703129)) (node (lf 15369789635) (lf 891803990382395424) (lf 15369789635) (lf 15369789635)) (lf 136354475335776))) (node (node (node (lf 1335431) (lf 1117009266021662744) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 116555749425224) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 828759097586614280) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1859795) (lf 972885284000301124) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 1008892085552283676) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 1035947768177016922) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101173905) (lf 8191102043237306908684) (lf 15101173905) (lf 15101173905)) (lf 3277083)) (node (node (lf 46732801187861) (lf 864790089333997620) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466531) (lf 1103478675795738646) (lf 1466531) (lf 1466531)) (node (lf 50033349713947) (lf 7231871356900223533078) (lf 50033349713947) (lf 50033349713947)) (lf 954848891969896476)) (node (node (lf 87421711769747) (lf 954863183674900534) (lf 87421711769747) (lf 87421711769747)) (node (lf 12752076954) (lf 630578716770140168) (lf 12752076954) (lf 12752076954)) (node (lf 61029808365607) (lf 972886377069330464) (lf 61029808365607) (lf 61029808365607)) (lf 6346382606463792283672))) (node (node (node (lf 4630618117) (lf 83570400772120) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 126451354222664) (lf 15369412773) (lf 15369412773)) (node (lf 48383411126280) (lf 7453340364479616499720) (lf 48383411126280) (lf 48383411126280)) (node (lf 17249018073) (lf 8191327250706466537534) (lf 17249018073) (lf 17249018073))) (node (node (lf 647215) (lf 819749697295401004) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 1035953265735155812) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 981901281160872082) (lf 7969885229540465754124) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195179)) (node (node (lf 117110136283269) (lf 7822338320538517733428) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 1103489671851704356) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 7969849206241004863510) (lf 794719) (lf 794719)) (lf 136350985707564)) (node (node (lf 17594132414476) (lf 1117018064128081974) (lf 17594132414476) (lf 17594132414476)) (node (lf 12819292319) (lf 675614713043927048) (lf 12819292319) (lf 12819292319)) (node (lf 135805189808295) (lf 8191237164420267802660) (lf 135805189808295) (lf 135805189808295)) (lf 8486276976612030644248))) (node (node (node (lf 73735) (lf 819740898920677404) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 112157703094348) (lf 15503646887) (lf 15503646887)) (node (lf 5167988748) (lf 6124985642184786214924) (lf 5167988748) (lf 5167988748)) (lf 3162371)) (node (node (lf 7600842271574581133446) (lf 8486421102795223040044) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 1103478674856214536) (lf 16040468655) (lf 16040468655)) (node (lf 6376071239) (lf 882786895388737556) (lf 6376071239) (lf 6376071239)) (lf 3195211)) (node (node (lf 819738705199775878) (lf 981883682330198068) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 1103500667370799146) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332622901280) (lf 882806692369694746) (lf 53332622901280) (lf 53332622901280)) (lf 116553870278663)) (node (node (lf 6375596059) (lf 8412670166292385923136) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 738665108095631368) (lf 5033730115) (lf 5033730115)) (node (lf 130307430383788) (lf 8191237165519779430438) (lf 130307430383788) (lf 130307430383788)) (lf 7822239225953552613400)))) (node (node (node (node (lf 286731) (lf 83570400493592) (lf 286731) (lf 286731)) (node (lf 87046200935750735069642768) (lf 1035933474928508992) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926090784102505085681668) (lf 6494001586253917896712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 925744) (lf 7969876242132420296752) (lf 925744) (lf 925744))) (node (node (lf 352267) (lf 8043735265026314502172) (lf 352267) (lf 352267)) (node (lf 828759099600830600) (lf 116555749605460) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449862223) (lf 738667307118886924) (lf 7449862223) (lf 7449862223)) (lf 3293455)) (node (node (lf 12013707411) (lf 1035922479812231212) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 1103464382010146836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930389) (lf 7969885233938512265236) (lf 136904298930389) (lf 136904298930389)) (lf 954846692946640920)) (node (node (lf 119307280490633) (lf 1026920777310076982) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614280857) (lf 1103512763743715396) (lf 136901614280857) (lf 136901614280857)) (node (lf 1035953273856082082) (lf 972874282441244704) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 136354743804004))) (node (node (node (lf 1597579) (lf 981868289167409176) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 119854284357704) (lf 55528894275619) (lf 55528894275619)) (node (lf 6912811079) (lf 7453277314084833198088) (lf 6912811079) (lf 6912811079)) (node (lf 2040053) (lf 972886383511928902) (lf 2040053) (lf 2040053))) (node (node (lf 112710479093893) (lf 1117018062383251484) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299309580) (lf 136354072445018) (lf 26391299309580) (lf 26391299309580)) (node (lf 123159128408208) (lf 8191147079233580695564) (lf 123159128408208) (lf 123159128408208)) (lf 3211553)) (node (node (lf 99516339626131) (lf 8486367063997741006900) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557179428) (lf 1103503964563554326) (lf 3557179428) (lf 3557179428)) (node (lf 50033282596890) (lf 828759098526138390) (lf 50033282596890) (lf 50033282596890)) (lf 810742499986800684)) (node (node (lf 120407060603027) (lf 8412697182392592056374) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211743) (lf 7231754255613330292744) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040911075) (lf 828753601907441700) (lf 16040911075) (lf 16040911075)) (lf 7822122132363240767512))) (node (node (node (lf 9463472261) (lf 7822194192156302082076) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 8043735291414593568844) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 7969876220142187741192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105589) (lf 8781541999571487998020) (lf 2105589) (lf 2105589))) (node (node (lf 1302673) (lf 8043645201829859950636) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 136354743582820) (lf 3288719399) (lf 3288719399)) (node (lf 48384216547348) (lf 8191327223218675843084) (lf 48384216547348) (lf 48384216547348)) (lf 3178801)) (node (node (lf 7822230218758660702340) (lf 1117004869854134324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 30239925518358) (lf 1103503965503078436) (lf 30239925518358) (lf 30239925518358)) (node (lf 778319) (lf 8191237156723686408214) (lf 778319) (lf 778319)) (lf 1026919677798285323)) (node (node (lf 86321998758028) (lf 136351656525878) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362584112) (lf 828744803935240200) (lf 4362584112) (lf 4362584112)) (node (lf 2040039) (lf 828759099599880230) (lf 2040039) (lf 2040039)) (lf 6715425574329711493144))) (node (node (node (lf 1122439) (lf 8486322014807327686684) (lf 1122439) (lf 1122439)) (node (lf 1368229) (lf 8412697198885266473044) (lf 1368229) (lf 1368229)) (node (lf 15906480331) (lf 7010429357724455305228) (lf 15906480331) (lf 15906480331)) (lf 3318163)) (node (node (lf 3288473613) (lf 8412670155297269645356) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 1103490769484300296) (lf 12819226791) (lf 12819226791)) (node (lf 6375923735) (lf 828752501322055700) (lf 6375923735) (lf 6375923735)) (lf 3318163)) (node (node (lf 18143619768341) (lf 1008905279691817012) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 1103489672657010736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490649) (lf 7305793443383040573466) (lf 141302345490649) (lf 141302345490649)) (lf 126452897726536)) (node (node (lf 10671579287) (lf 1117009268706017344) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 101164196823048) (lf 13624713411) (lf 13624713411)) (node (lf 7584211047) (lf 7305703380186586021930) (lf 7584211047) (lf 7584211047)) (lf 8486322012608304431128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412634115505134338072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 136352327663680) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 7305658325498614562824) (lf 125908377247941) (lf 125908377247941)) (node (lf 6577340466) (lf 8191246178216592326704) (lf 6577340466) (lf 6577340466))) (node (node (lf 1400971) (lf 1117009266290098204) (lf 1400971) (lf 1400971)) (node (lf 10994736874783114616842) (lf 8486511200076538052698) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1958095) (lf 882782497342226444) (lf 1958095) (lf 1958095)) (lf 3162391)) (node (node (lf 14161207443) (lf 819754093060210740) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 134702523645972) (lf 3557187603) (lf 3557187603)) (node (lf 136354476007636) (lf 882787994900365334) (lf 136354476007636) (lf 136354476007636)) (lf 1035911486239457304)) (node (node (lf 972878684850667668) (lf 136351656247350) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16711622809) (lf 1103503968053215306) (lf 16711622809) (lf 16711622809)) (node (lf 55531914428452) (lf 118759604551712) (lf 55531914428452) (lf 55531914428452)) (lf 16643866631))) (node (node (node (lf 7158066364012550996100) (lf 1008889886529028120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 123152416637000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126457193447558) (lf 882806691161735176) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712130791) (lf 999910180299456586) (lf 16712130791) (lf 16712130791))) (node (node (lf 7526974222789667537028) (lf 136349911744540) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 1026943867859796064) (lf 130304007577771) (lf 130304007577771)) (node (lf 696403) (lf 999900281742016524) (lf 696403) (lf 696403)) (lf 3195173)) (node (node (lf 99516339658901) (lf 954862082686779444) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740181) (lf 134701985955872) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244874) (lf 855785094336987158) (lf 122060489244874) (lf 122060489244874)) (lf 94567060275244)) (node (node (lf 8043492070650799079562) (lf 1117012566569861174) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228309039) (lf 8190984947447971807240) (lf 4228309039) (lf 4228309039)) (node (lf 16040911015) (lf 7969786163542802956324) (lf 16040911015) (lf 16040911015)) (lf 702645111867277336))) (node (node (node (lf 10000375941) (lf 7084360458003596869660) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 1117012568046256204) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439491) (lf 8191246156226359771144) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449862207) (lf 8781650087062056714310) (lf 7449862207) (lf 7449862207))) (node (node (lf 1433739) (lf 954857684640268332) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 16643915882) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 7305586274501646270484) (lf 119311307530389) (lf 119311307530389)) (lf 3350935)) (node (node (lf 30238650343447) (lf 8486457135990288580660) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505339063) (lf 1103486373450989606) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926708908190) (lf 8191246163922941165590) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 136351522545716)) (node (node (lf 10537304204) (lf 105560230395968) (lf 10537304204) (lf 10537304204)) (node (lf 141300197744817) (lf 7969669054559328321544) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030076604459) (lf 891813892429758502) (lf 61030076604459) (lf 61030076604459)) (lf 8043591147639215128600))) (node (node (node (lf 1122313) (lf 8043645193033766928412) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 1117012568583127124) (lf 1515687) (lf 1515687)) (node (lf 130305886871693) (lf 7969660049559096819724) (lf 130305886871693) (lf 130305886871693)) (lf 3260681)) (node (node (lf 9731940489) (lf 1117009267363840044) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 1103512759717183496) (lf 62126769446959) (lf 62126769446959)) (node (lf 51682952658966) (lf 828759098391920660) (lf 51682952658966) (lf 51682952658966)) (lf 3219847)) (node (node (lf 48930482233367) (lf 1026919678603984948) (lf 48930482233367) (lf 48930482233367)) (node (lf 136901614297269) (lf 1103512762401538096) (lf 136901614297269) (lf 136901614297269)) (node (lf 1859683) (lf 792723697592205344) (lf 1859683) (lf 1859683)) (lf 112157300195339)) (node (node (lf 14966579351) (lf 981890278997311552) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 909801896485847048) (lf 14161600707) (lf 14161600707)) (node (lf 7449960527) (lf 891813892698193962) (lf 7449960527) (lf 7449960527)) (lf 8043645190834743672856)))) (node (node (node (node (lf 1335429) (lf 8412670144302153367576) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 1008922871206674504) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839618) (lf 828755799051681800) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2007219) (lf 891817192172601406) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 981870487788011548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 8486529214475047567450) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 7305649320498383061004) (lf 14966972615) (lf 14966972615)) (lf 3293463)) (node (node (lf 29139004497941) (lf 8486322028001467220020) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 1103503964429336596) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454554264) (lf 7231862349700968775702) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 810733703893778460)) (node (node (lf 1269787) (lf 8043735279319965663286) (lf 1269787) (lf 1269787)) (node (lf 12819194011) (lf 1103512765488545886) (lf 12819194011) (lf 12819194011)) (node (lf 15906676901) (lf 891820483057057824) (lf 15906676901) (lf 15906676901)) (lf 16643915783))) (node (node (node (lf 2483101701) (lf 1026904285038542872) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 125351439925320) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 999900281473581064) (lf 40136939708425) (lf 40136939708425)) (node (lf 17249018103) (lf 7305793463174249873470) (lf 17249018103) (lf 17249018103))) (node (node (lf 647185) (lf 819749695013699628) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 1117019166458298464) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 7305793435686459179020) (lf 14295916739) (lf 14295916739)) (lf 3227943)) (node (node (lf 117110136316053) (lf 1035926877187407924) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098979476296319124) (lf 1103473179177041956) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999919527894007962) (lf 999900282413105174) (lf 999919527894007962) (lf 999919527894007962)) (lf 94565113888779)) (node (node (lf 15944730714125) (lf 1008906379606097974) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 828743704423596040) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526567) (lf 999900283352629284) (lf 131407143526567) (lf 131407143526567)) (lf 6715389545532692463640))) (node (node (node (lf 13221666949) (lf 8412526031313100505116) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1117018065604477004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 5534689831825006821388) (lf 981897982089117834) (lf 981897982089117834)) (lf 17249018081)) (node (node (lf 1695879) (lf 94565114118188) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 134699301470216) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109332) (lf 7305604288900155785236) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162439)) (node (node (lf 100615582834835) (lf 8265123228703135580212) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 1103503965637296166) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177917086) (lf 101165404782618) (lf 122610177917086) (lf 122610177917086)) (lf 105560230330379)) (node (node (lf 4228128799) (lf 918839884616663104) (lf 4228128799) (lf 4228128799)) (node (lf 140750441922736) (lf 828747002958528520) (lf 140750441922736) (lf 140750441922736)) (node (lf 58830449360938) (lf 1071957877524906022) (lf 58830449360938) (lf 58830449360938)) (lf 810731502924365848))) (node (node (node (lf 79791760533807327459983364) (lf 1116998271173656604) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450149) (lf 1008922872280514644) (lf 1450149) (lf 1450149)) (node (lf 130305886822541) (lf 7231799293808627335180) (lf 130305886822541) (lf 130305886822541)) (lf 3244301)) (node (node (lf 1450129) (lf 981879284283686956) (lf 1450129) (lf 1450129)) (node (lf 11215908654132681342992) (lf 1103478675124649996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973385241) (lf 891813891221798932) (lf 5973385241) (lf 5973385241)) (lf 116557292929035)) (node (node (lf 48929945329673) (lf 1117019163505508404) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 134704671424600) (lf 12416639129) (lf 12416639129)) (node (lf 7181492323) (lf 972867685371379744) (lf 7181492323) (lf 7181492323)) (lf 1008926169741606923)) (node (node (lf 35736342749213) (lf 8486511185782886891584) (lf 35736342749213) (lf 35736342749213)) (node (lf 8338874188302428700867) (lf 6272631650169745866760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040902862) (lf 7305793452179133595690) (lf 16040902862) (lf 16040902862)) (lf 864774698452910104))))) (node (node (node (node (node (lf 155653) (lf 1008889885857742872) (lf 155653) (lf 155653)) (node (lf 53328528744465) (lf 1026926275673751616) (lf 53328528744465) (lf 53328528744465)) (node (lf 55530505183301) (lf 7305649318299359805448) (lf 55530505183301) (lf 55530505183301)) (node (lf 925806) (lf 1071957878195994672) (lf 925806) (lf 925806))) (node (node (lf 684626317392527492) (lf 7822338307344378200092) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1515697) (lf 1035944469642133588) (lf 1515697) (lf 1515697)) (node (lf 7449731147) (lf 7305604284502109274124) (lf 7449731147) (lf 7449731147)) (lf 3211535)) (node (node (lf 1812127763) (lf 1117015864433705004) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1103500665357533196) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332377) (lf 7305793440084505690132) (lf 53332287332377) (lf 53332287332377)) (lf 810731504870522904)) (node (node (lf 101715094462601) (lf 864791191127326774) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184565) (lf 1103490773510832196) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369789603) (lf 999890383049900064) (lf 15369789603) (lf 15369789603)) (lf 1035953267949748324))) (node (node (node (lf 1597575) (lf 8265123213309972791320) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 136353669611592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528771) (lf 7010555456314998652936) (lf 4899528771) (lf 4899528771)) (node (lf 1859763) (lf 999906881764573252) (lf 1859763) (lf 1859763))) (node (node (lf 112710479126669) (lf 1008892085954936860) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 1035947768579670106) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034073292) (lf 7453250294686092181516) (lf 15034073292) (lf 15034073292)) (lf 3293467)) (node (node (lf 83418980732527781374738436) (lf 7822284277342989189172) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 134702523662358) (lf 1466515) (lf 1466515)) (node (lf 51683154083914) (lf 7305658333195195957270) (lf 51683154083914) (lf 51683154083914)) (lf 85769020735499)) (node (node (lf 10671595675) (lf 954863184077553718) (lf 10671595675) (lf 10671595675)) (node (lf 11946770586) (lf 6124949611188743929864) (lf 11946770586) (lf 11946770586)) (node (lf 61029808136231) (lf 999907975236206624) (lf 61029808136231) (lf 61029808136231)) (lf 6715317487938654404632))) (node (node (node (lf 2483200005) (lf 136349643259928) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 7517061192) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 7969849198544423469064) (lf 1663051) (lf 1663051)) (node (lf 17249018041) (lf 7453376426261984362564) (lf 17249018041) (lf 17249018041))) (node (node (lf 81605370723245044590002182) (lf 819749697698054188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 1035953266137808996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 8191246158425383026700) (lf 1744981) (lf 1744981)) (lf 3244331)) (node (node (lf 6641530511650192507012) (lf 8043699249423435006004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307581975) (lf 1103490771363348516) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338127) (lf 8191210135125922136086) (lf 6510338127) (lf 6510338127)) (lf 98965106786356)) (node (node (lf 15944663597068) (lf 1035927977370370102) (lf 15944663597068) (lf 15944663597068)) (node (lf 864796144030826654) (lf 6051207670890045292552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870067985174806694) (lf 7969885242734605287460) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 774702705905336344))) (node (node (node (lf 188423) (lf 7822239228152575868956) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 136353132920908) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336164282380) (lf 6272559594774731063308) (lf 42336164282380) (lf 42336164282380)) (lf 3187075)) (node (node (lf 1187857) (lf 1117004869317263404) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 134702523547656) (lf 11745452199) (lf 11745452199)) (node (lf 6376071191) (lf 891794094777696276) (lf 6376071191) (lf 6376071191)) (lf 3244363)) (node (node (lf 819742003801809030) (lf 1117012566435643444) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653869361651925142) (lf 1103503965905731626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510329888) (lf 891813891624452122) (lf 6510329888) (lf 6510329888)) (lf 116557292929096)) (node (node (lf 4228112407) (lf 8486457142587358347328) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 747672307484590088) (lf 5570601027) (lf 5570601027)) (node (lf 1957999) (lf 7969885243834116915238) (lf 1957999) (lf 1957999)) (lf 8043600154838469885976)))) (node (node (node (node (lf 548875) (lf 136349642981400) (lf 548875) (lf 548875)) (node (lf 87046201075363972919787536) (lf 1117019164310814784) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289283) (lf 828753600028393480) (lf 117111747289283) (lf 117111747289283)) (node (lf 811091) (lf 8191237171017337569328) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 8412670146501176623132) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 136353669791828) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 747674506507845644) (lf 1695947) (lf 1695947)) (lf 3326223)) (node (node (lf 14161191059) (lf 94565517049900) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1103472078591655956) (lf 1466419) (lf 1466419)) (node (lf 123709622493337) (lf 8191246162823429537812) (lf 123709622493337) (lf 123709622493337)) (lf 1008889888475185176)) (node (node (lf 119309428007061) (lf 1035927976699035702) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526425) (lf 1103500669249847366) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 999895880608120864) (lf 1876069) (lf 1876069)) (lf 126450951569419))) (node (node (node (lf 1335443) (lf 1117012564556595224) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 136354072313928) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 7969786148149640167432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 999907981276201030) (lf 2007269) (lf 2007269))) (node (node (lf 112711552835717) (lf 1035913683719208988) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741830492172) (lf 136354072494170) (lf 24741830492172) (lf 24741830492172)) (node (lf 15034073232) (lf 882806691430170636) (lf 15034073232) (lf 15034073232)) (lf 3244321)) (node (node (lf 117108525670547) (lf 864790092018352180) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557179412) (lf 1103490770692259866) (lf 3557179412) (lf 3557179412)) (node (lf 122610245066907) (lf 7231916392896497319958) (lf 122610245066907) (lf 122610245066907)) (lf 810742494416699403)) (node (node (lf 14698127515) (lf 8486484158687564480566) (lf 14698127515) (lf 14698127515)) (node (lf 4362592311) (lf 7305541231908302716936) (lf 4362592311) (lf 4362592311)) (node (lf 15504007367) (lf 7305658340891777351716) (lf 15504007367) (lf 15504007367)) (lf 8043483061248158040088))) (node (node (node (lf 10000343173) (lf 8486276978811053899804) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 8486457149184428113996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 8191237149027105013768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105581) (lf 7969903274725300846660) (lf 2105581) (lf 2105581))) (node (node (lf 1433745) (lf 864785693971841068) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 126451354255462) (lf 4228259887) (lf 4228259887)) (node (lf 46734747664404) (lf 675621310113693716) (lf 46734747664404) (lf 46734747664404)) (lf 3211569)) (node (node (lf 7822230220957683957892) (lf 8043735278220454035508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 1103512761596231716) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025195727) (lf 8781532967083465801750) (lf 123710025195727) (lf 123710025195727)) (lf 1035926879670681652)) (node (node (lf 10537353364) (lf 136351656575030) (lf 10537353364) (lf 10537353364)) (node (lf 4362584096) (lf 7010438362724686807048) (lf 4362584096) (lf 4362584096)) (node (lf 2040037) (lf 7305703377987562766374) (lf 2040037) (lf 2040037)) (lf 7084360455804573614104))) (node (node (node (lf 1237127) (lf 819740901605031964) (lf 1237127) (lf 1237127)) (node (lf 12416589991) (lf 8486484175180238897236) (lf 12416589991) (lf 12416589991)) (node (lf 13758980237) (lf 7231790286609372577804) (lf 13758980237) (lf 13758980237)) (lf 3178761)) (node (node (lf 2214731785) (lf 8486457131592242069548) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 1103492968507588616) (lf 16040452263) (lf 16040452263)) (node (lf 51682952757318) (lf 828753600833699860) (lf 51682952757318) (lf 51682952757318)) (lf 3285391)) (node (node (lf 13745439023113) (lf 1008905280094470196) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 1103490772168654896) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821471) (lf 7969885237237047148570) (lf 17248821471) (lf 17248821471)) (lf 9060565064)) (node (node (lf 12819095707) (lf 8265123235300205346880) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 855758700152094728) (lf 14161584323) (lf 14161584323)) (node (lf 62129856897071) (lf 7969786166841337839658) (lf 62129856897071) (lf 62129856897071)) (lf 819738702581776408)))) (node (node (node (node (lf 1106053) (lf 1117004867975086104) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1035940071326974024) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 7453232278088559411208) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023669) (lf 8191327243009885143088) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 8265123215508996046876) (lf 1663115) (lf 1663115)) (node (lf 10994736874783047434250) (lf 1008926170412744794) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893198023) (lf 891789696731185164) (lf 13893198023) (lf 13893198023)) (lf 3211543)) (node (node (lf 14161240211) (lf 7822239241346715402292) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1103486372243030036) (lf 12282405043) (lf 12282405043)) (node (lf 123159866671256) (lf 891795194289324054) (lf 123159866671256) (lf 123159866671256)) (lf 83571944325144)) (node (node (lf 7969822186296669536392) (lf 8043699250522946633782) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9150449853405433594008) (lf 1103512764146368586) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6778552356) (lf 122058139484192) (lf 6778552356) (lf 6778552356)) (lf 16644104298))) (node (node (node (lf 1089541) (lf 1008889886931681304) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 123152819290184) (lf 12148056227) (lf 12148056227)) (node (lf 126457663250566) (lf 891813890416492552) (lf 126457663250566) (lf 126457663250566)) (node (lf 16712130743) (lf 999917876880851032) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046280383705464964) (lf 810742495758942252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1117018066946654304) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1071957875780075532) (lf 6107603027) (lf 6107603027)) (lf 3227941)) (node (node (lf 117108525703317) (lf 981883680853655604) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517816152213) (lf 16443179040) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489244826) (lf 882806692101259286) (lf 122060489244826) (lf 122060489244826)) (lf 954857688331354156)) (node (node (lf 1286173) (lf 8412724203990356328502) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 5534689829625983565832) (lf 4228309023) (lf 4228309023)) (node (lf 16577781959) (lf 882806693040783396) (lf 16577781959) (lf 16577781959)) (lf 702645112269930520))) (node (node (node (lf 11074117765) (lf 810733699665920028) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 1117015866581188684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 7969903241739952013320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 901214) (lf 8191327257303536304202) (lf 901214) (lf 901214))) (node (node (lf 1695883) (lf 981879282807144492) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1103458883646619656) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 7969669061156398088212) (lf 117112149942421) (lf 117112149942421)) (lf 3195205)) (node (node (lf 3691192343) (lf 954862084163272756) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 1103489671985922086) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373598) (lf 8781541974282720559126) (lf 123160269373598) (lf 123160269373598)) (lf 136351522578484)) (node (node (lf 1302559) (lf 105560633049152) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 8191029983444245594120) (lf 106115624272048) (lf 106115624272048)) (node (lf 60480320979018) (lf 909828290939273254) (lf 60480320979018) (lf 60480320979018)) (lf 8264952076524132401176))) (node (node (node (lf 40133852209157) (lf 8265006121918684200988) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368201) (lf 8412724220483030745172) (lf 1368201) (lf 1368201)) (node (lf 15906480325) (lf 8191020978444014092300) (lf 15906480325) (lf 15906480325)) (lf 3293449)) (node (node (lf 11879456909) (lf 8265123224305089069100) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1103463281961631756) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 7969786154746709934100) (lf 1777753) (lf 1777753)) (lf 83571943604235)) (node (node (lf 48929945346057) (lf 1117018063993864244) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526455) (lf 134703329247300) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 855774093314916384) (lf 6913040483) (lf 6913040483)) (lf 112157702848523)) (node (node (lf 14966841503) (lf 981890279399964736) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 972852292208558088) (lf 15235342531) (lf 15235342531)) (node (lf 7449960495) (lf 972878685991010346) (lf 7449960495) (lf 7449960495)) (lf 8265006119719660945432)))) (node (node (node (node (lf 1597573) (lf 8486457120597125791768) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 1026937269984591944) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 7305676339897124077576) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023651) (lf 972881985465417790) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 981870488190664732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 1026940568922259546) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 7969732107153134878732) (lf 16040714439) (lf 16040714439)) (lf 3162395)) (node (node (lf 46731190542357) (lf 819754095341912116) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499315) (lf 134700240994326) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 7305649325995941199894) (lf 1794139) (lf 1794139)) (lf 864776894657298443)) (node (node (lf 10404098780955983101962) (lf 8265096208204882935862) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12013887643) (lf 5460866824533992112136) (lf 12013887643) (lf 12013887643)) (node (lf 15369543845) (lf 972885277557686304) (lf 15369543845) (lf 15369543845)) (lf 16644104304))) (node (node (node (lf 4630585349) (lf 1026904285441196056) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 125351842578504) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 1071957875511640072) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303956299993) (lf 7969876249829001691198) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 385035) (lf 7822239236948668891180) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 123152819372128) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 7969876222341210996748) (lf 14295916691) (lf 14295916691)) (lf 3260711)) (node (node (lf 99516339626117) (lf 98963160629300) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 1103478676735262756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 1071957876451164182) (lf 1826911) (lf 1826911)) (lf 94567328989228)) (node (node (lf 18143888187405) (lf 1117015865104793654) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 7305577260705321746440) (lf 12953575583) (lf 12953575583)) (node (lf 127008828350631) (lf 1071957877390688292) (lf 127008828350631) (lf 127008828350631)) (lf 774702703623634968))) (node (node (node (lf 13221798021) (lf 8486313007608072929308) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 1035940071595622476) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 5682263784414951669772) (lf 1679437) (lf 1679437)) (lf 17249018049)) (node (node (lf 1433759) (lf 94565516771372) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1103472077786349576) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 7969687075554907602964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227975)) (node (node (lf 100615985504407) (lf 8412697181293080428596) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 1103512761730449446) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 891797393312579610) (lf 1843297) (lf 1843297)) (lf 105562445267008)) (node (node (lf 6375612447) (lf 1117004870659440704) (lf 6375612447) (lf 6375612447)) (node (lf 140750441873584) (lf 7305604282303086018568) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906676941) (lf 7969849215037097885734) (lf 15906676941) (lf 15906676941)) (lf 810731503327019032))) (node (node (node (lf 9740205138888510980100) (lf 954848888547246108) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 1117015867118059604) (lf 12416491657) (lf 12416491657)) (node (lf 1062962225558880396) (lf 7305586270103599759372) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3260685)) (node (node (lf 1204243) (lf 1117012565898772524) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 134702523580428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510288969) (lf 972878684514615316) (lf 6510288969) (lf 6510288969)) (lf 16644104203)) (node (node (lf 48930482233353) (lf 98963563561012) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622839) (lf 134705074077790) (lf 16711622839) (lf 16711622839)) (node (lf 7181459523) (lf 792724797103849504) (lf 7181459523) (lf 7181459523)) (lf 136354072313863)) (node (node (lf 35736342749209) (lf 1008911876761583680) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 6493992579054663139336) (lf 1613893) (lf 1613893)) (node (lf 16040902830) (lf 7969876238833885413418) (lf 16040902830) (lf 16040902830)) (lf 864774698855563288))))) (node (node (node (node (node (lf 286725) (lf 1026904284635660312) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 1117018064799170624) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042054213) (lf 7969732104954111623176) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584202800) (lf 7969849220534656024624) (lf 7584202800) (lf 7584202800))) (node (node (lf 106507) (lf 8412634117704157593628) (lf 106507) (lf 106507)) (node (lf 1450121) (lf 1035944470044786772) (lf 1450121) (lf 1450121)) (node (lf 6375989319) (lf 7453178237092054122508) (lf 6375989319) (lf 6375989319)) (lf 3244303)) (node (node (lf 10134659219) (lf 1117018063456993324) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1103503963892465676) (lf 11879686289) (lf 11879686289)) (node (lf 48933972287513) (lf 7969876226739257507860) (lf 48933972287513) (lf 48933972287513)) (lf 83571943997464)) (node (node (lf 119307280507017) (lf 864791191529979958) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 1103500669115629636) (lf 12416622745) (lf 12416622745)) (node (lf 15504007363) (lf 891806189405683744) (lf 15504007363) (lf 15504007363)) (lf 125351439925259))) (node (node (node (lf 1204363) (lf 8412697165899917639704) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1008926169741606984) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 7231916385199915925512) (lf 5302198343) (lf 5302198343)) (node (lf 1728691) (lf 1071964475802632260) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 1117015863359963164) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 1117019166055645274) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159128408208) (lf 7969759128750899150860) (lf 123159128408208) (lf 123159128408208)) (lf 3326235)) (node (node (lf 99516071190675) (lf 8043645206227906461748) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 1103489670912180246) (lf 1482805) (lf 1482805)) (node (lf 51683154083866) (lf 7969741119849947774998) (lf 51683154083866) (lf 51683154083866)) (lf 85769423388683)) (node (node (lf 120407194837147) (lf 1117009268034928694) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465551409306) (lf 6493884492663606050824) (lf 104465551409306) (lf 104465551409306)) (node (lf 60480052543558) (lf 1071965570347876384) (lf 60480052543558) (lf 60480052543558)) (lf 7084252369413516525592))) (node (node (node (lf 4630683653) (lf 136349643309080) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 16643866696) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 7305793433487435923464) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711884985) (lf 7969885260326791331908) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187979) (lf 1116992774689177644) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 125351842627684) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 8191264172823892541452) (lf 48933972254741) (lf 48933972254741)) (lf 3309867)) (node (node (lf 7822122132367603810436) (lf 8412634130898297126964) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34088551858214) (lf 1103492970386636836) (lf 34088551858214) (lf 34088551858214)) (node (lf 6510338079) (lf 7305793441184017317910) (lf 6510338079) (lf 6510338079)) (lf 918833285130780683)) (node (node (lf 17594132365324) (lf 1117019163639726134) (lf 17594132365324) (lf 17594132365324)) (node (lf 1581121) (lf 6124994647185017716744) (lf 1581121) (lf 1581121)) (node (lf 16711999717) (lf 8191327236412815376420) (lf 16711999717) (lf 16711999717)) (lf 774702706307989528))) (node (node (node (lf 319495) (lf 8043600157037493141532) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 136353132970060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167939596) (lf 6493920523659648335884) (lf 5167939596) (lf 5167939596)) (lf 3195139)) (node (node (lf 1140957193) (lf 8043735273822407524396) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 1103486371437723656) (lf 12819226795) (lf 12819226795)) (node (lf 5973270551) (lf 972858889278324756) (lf 5973270551) (lf 5973270551)) (lf 3260747)) (node (node (lf 819742003734659206) (lf 8412724202890844700724) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 134702523875376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510280736) (lf 972878684917268506) (lf 6510280736) (lf 6510280736)) (lf 125353386082376)) (node (node (lf 6375596055) (lf 954868681233039424) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 765686706262507528) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929895) (lf 8191246172719034187814) (lf 62129856929895) (lf 62129856929895)) (lf 8264961083723387158552)))) (node (node (node (node (lf 286739) (lf 7822338305145354944536) (lf 286739) (lf 286739)) (node (lf 87046201075363972785569808) (lf 105560633327680) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125907840311491) (lf 7010510420318724866056) (lf 125907840311491) (lf 125907840311491)) (node (lf 811059) (lf 7453376415266868084784) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 8486457122796149047324) (lf 1155211) (lf 1155211)) (node (lf 10994466657705893576714) (lf 136353669840980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695943) (lf 792710503452639244) (lf 1695943) (lf 1695943)) (lf 3195157)) (node (node (lf 10403111059) (lf 136350985437228) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1103473178103300116) (lf 3691421747) (lf 3691421747)) (node (lf 136903762026649) (lf 8191327227616722354196) (lf 136903762026649) (lf 136903762026649)) (lf 1026904286984699928)) (node (node (lf 828746454143238280) (lf 100062672257078) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711688377) (lf 1103503967784779846) (lf 16711688377) (lf 16711688377)) (node (lf 6778798148) (lf 107764488110112) (lf 6778798148) (lf 6778798148)) (lf 126451354222603))) (node (node (node (lf 1597587) (lf 8412724187497681911832) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 1026943867054456904) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263053914246) (lf 8191147077034557440008) (lf 113263053914246) (lf 113263053914246)) (node (lf 2007253) (lf 1071965575314260038) (lf 2007253) (lf 2007253))) (node (node (lf 112711552966797) (lf 85769424027676) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 8486529217773582450784) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034056848) (lf 891813890684928012) (lf 15034056848) (lf 15034056848)) (lf 3277089)) (node (node (lf 117110136283283) (lf 1116998272784269364) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140413874196) (lf 134701180551200) (lf 29140413874196) (lf 29140413874196)) (node (lf 122610245001371) (lf 7305703369191469744150) (lf 122610245001371) (lf 122610245001371)) (lf 819749699241558060)) (node (node (lf 14698143899) (lf 981884781439172662) (lf 14698143899) (lf 14698143899)) (node (lf 4362592303) (lf 7453115184498247565320) (lf 4362592303) (lf 4362592303)) (node (lf 16577847527) (lf 7305676355290286866468) (lf 16577847527) (lf 16577847527)) (lf 8412417942723020161048))) (node (node (node (lf 11074084997) (lf 1116987276057215004) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 954875278705459276) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 7453376393276635529224) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007277) (lf 8191327254005001420868) (lf 2007277) (lf 2007277))) (node (node (lf 1695889) (lf 1116998272247398444) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 136354877751398) (lf 7449485359) (lf 7449485359)) (node (lf 48384216432660) (lf 828744804740546580) (lf 48384216432660) (lf 48384216432660)) (lf 3309873)) (node (node (lf 7822230220957885309060) (lf 8265096207105371308084) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015777091751) (lf 1103478676869480486) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195679) (lf 7453376400973216923670) (lf 123710025195679) (lf 123710025195679)) (lf 98963160465419)) (node (node (lf 10537353356) (lf 954868679756546112) (lf 10537353356) (lf 10537353356)) (node (lf 4362469408) (lf 7231799291609604079624) (lf 4362469408) (lf 4362469408)) (node (lf 16644882660) (lf 855785095410728998) (lf 16644882660) (lf 16644882660)) (lf 810731500642664472))) (node (node (node (lf 1368199) (lf 1116992773615435804) (lf 1368199) (lf 1368199)) (node (lf 1450151) (lf 981901274113589332) (lf 1450151) (lf 1450151)) (node (lf 130305886871749) (lf 7305577262904345001996) (lf 130305886871749) (lf 130305886871749)) (lf 3211529)) (node (node (lf 3288473609) (lf 954857686116761644) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 1103500665089097736) (lf 16040583343) (lf 16040583343)) (node (lf 51682952757270) (lf 7305658332095684329492) (lf 51682952757270) (lf 51682952757270)) (lf 3252619)) (node (node (lf 48929945346069) (lf 1117015864970575924) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 1103500667773452336) (lf 12416639157) (lf 12416639157)) (node (lf 17248821465) (lf 747687700647411744) (lf 17248821465) (lf 17248821465)) (lf 9060614216)) (node (node (lf 14966579355) (lf 8412697187890150195264) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 882780298318970888) (lf 15235326147) (lf 15235326147)) (node (lf 7584211023) (lf 8191147095726255112234) (lf 7584211023) (lf 7584211023)) (lf 864774696171208728)))) (node (node (node (node (lf 1138821) (lf 8043735262827291246616) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 112157702848584) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 7969741112153366380552) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007267) (lf 8781623053369664536624) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 8412697168098940895260) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 1008926170815397978) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 972854491231813644) (lf 14966972619) (lf 14966972619)) (lf 3227927)) (node (node (lf 1220629) (lf 8043600170231632674868) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 1103489670777962516) (lf 1482931) (lf 1482931)) (node (lf 136354006204568) (lf 972859988789952534) (lf 136354006204568) (lf 136354006204568)) (lf 136349643497496)) (node (node (lf 972878684850667656) (lf 918834387058524214) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819259563) (lf 1103503968992739416) (lf 12819259563) (lf 12819259563)) (node (lf 15369789637) (lf 130854232637472) (lf 15369789637) (lf 15369789637)) (lf 16643866635))) (node (node (node (lf 872488965) (lf 1117015863091527704) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 136354475016264) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 909828288926007304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781943) (lf 1071975470918910040) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046286980976582794) (lf 7822230229749414133804) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1035951066711900256) (lf 97318390243469) (lf 97318390243469)) (node (lf 745555) (lf 7453340366678639755276) (lf 745555) (lf 745555)) (lf 3162407)) (node (node (lf 99516071190661) (lf 1008905279020531764) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 134703328296992) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489179290) (lf 891813891356016662) (lf 122060489179290) (lf 122060489179290)) (lf 1008900880973791243)) (node (node (lf 18143888236565) (lf 8486511180285328752694) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 5682263782215928414216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15503777959) (lf 891813892295540772) (lf 15503777959) (lf 15503777959)) (lf 1116978479695626264))) (node (node (node (lf 13221601413) (lf 7822230220953321111580) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 8486529206778466173004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 8191264170624869285896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 901182) (lf 8781650096957661364312) (lf 901182) (lf 901182))) (node (node (lf 1302663) (lf 1008900880974020652) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 1103463281693196296) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 6051225691885624573972) (lf 119311307415701) (lf 119311307415701)) (lf 3227973)) (node (node (lf 3691241495) (lf 954862084565925940) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669463) (lf 1103490771497566246) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008928926708908190) (lf 8191327228716233981974) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 100064618414134)) (node (node (lf 2214846491) (lf 136352327336000) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119024) (lf 8781325793804024987656) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 60480320978986) (lf 972878685722574886) (lf 60480320978986) (lf 60480320978986)) (lf 8412526029114077249560))) (node (node (node (lf 40133852274697) (lf 864776897476165660) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416589989) (lf 8486511196778003169364) (lf 12416589989) (lf 12416589989)) (node (lf 13758931085) (lf 8781316788803793485836) (lf 13758931085) (lf 13758931085)) (lf 3178765)) (node (node (lf 1187981) (lf 8412697176895033917484) (lf 1187981) (lf 1187981)) (node (lf 62125695672337) (lf 134699569905676) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510288981) (lf 855785094202769428) (lf 6510288981) (lf 6510288981)) (lf 85771235328007)) (node (node (lf 18143619751945) (lf 1035926877456089140) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719513) (lf 134703463465030) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181475939) (lf 882795691481792544) (lf 7181475939) (lf 7181475939)) (lf 1008922871206674439)) (node (node (lf 999903581552459926) (lf 1117012567240949824) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161633475) (lf 999873890375434248) (lf 14161633475) (lf 14161633475)) (node (lf 7449927759) (lf 999900283755282474) (lf 7449927759) (lf 7449927759)) (lf 8412580072309605793816)))) (node (node (node (node (lf 1138823) (lf 954846691000483864) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 1035944469373550664) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 7453250292487068925960) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023635) (lf 891820490707484740) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 1117012564825030684) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1026940569324912730) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 828753600296828940) (lf 16040845519) (lf 16040845519)) (lf 3195163)) (node (node (lf 46732801155093) (lf 819754095744565300) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 1103472078725873686) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905995) (lf 7969732112650693017622) (lf 52232909905995) (lf 52232909905995)) (lf 85770967253020)) (node (node (lf 85232590831888008332066826) (lf 8412670160794827784246) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752142506) (lf 5534653800828964536328) (lf 12752142506) (lf 12752142506)) (node (lf 9003074083391570215076) (lf 999906875724562464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 16643915787))) (node (node (node (lf 1409392645) (lf 1117018062114816024) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 136354743484488) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 7231979435594699227144) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130777) (lf 7969885257028256448574) (lf 16712130777) (lf 16712130777))) (node (node (lf 385031) (lf 8043600165833586163756) (lf 385031) (lf 385031)) (node (lf 1062946280693907620) (lf 136354475098208) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 8191237151226128269324) (lf 14698569923) (lf 14698569923)) (lf 3309863)) (node (node (lf 117108525670533) (lf 98963563282484) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098977826827436180) (lf 134702523777060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338139) (lf 7231979443291280621590) (lf 6510338139) (lf 6510338139)) (lf 94565516541963)) (node (node (lf 144131132739452940) (lf 8486529194683838267446) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 106115691372703) (lf 7969660047360073564168) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805726941383) (lf 7969849213937586257956) (lf 135805726941383) (lf 135805726941383)) (lf 7822194189957278826520))) (node (node (node (lf 7231862348606289805445) (lf 810733702350274588) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290339) (lf 1035940071998275660) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 666609712812425228) (lf 42336231399437) (lf 42336231399437)) (lf 17248821441)) (node (node (lf 1695903) (lf 136350985158700) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1103473177297993736) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 738671705165398036) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293511)) (node (node (lf 6715326495144419672198) (lf 8486484157588052852788) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 134702523826218) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690018337) (lf 972862187813208090) (lf 53332690018337) (lf 53332690018337)) (lf 105560632983563)) (node (node (lf 2080595991) (lf 8043735284817523802176) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 7453178234893030866952) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 7305793449980110340134) (lf 15906676909) (lf 15906676909)) (lf 1116991673835356184))) (node (node (node (lf 9740205143287027277830) (lf 1026906483658915868) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515685) (lf 8486529211176512684116) (lf 1515685) (lf 1515685)) (node (lf 1695823) (lf 7969669056758351577100) (lf 1695823) (lf 1695823)) (lf 3293453)) (node (node (lf 1543675923) (lf 8486511174787770613804) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 1103486371706159116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510288921) (lf 999900282278887444) (lf 6510288921) (lf 6510288921)) (lf 702645113813434392)) (node (node (lf 84122774184073) (lf 136351522308148) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297241) (lf 134706147819630) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181459491) (lf 101166210138144) (lf 7181459491) (lf 7181459491)) (lf 123152416636939)) (node (node (lf 35736342732825) (lf 1008911877164236864) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734143692867) (lf 828752500516749320) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040706222) (lf 882806693846089776) (lf 16040706222) (lf 16040706222)) (lf 1116998270905221144))))) (node (node (node (node (node (lf 548869) (lf 83569997840408) (lf 548869) (lf 548869)) (node (lf 87045020344130017658339344) (lf 1035933474525855808) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 6272640657369000624136) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584202800) (lf 7305793455477668479024) (lf 7584202800) (lf 7584202800))) (node (node (lf 221195) (lf 1117004868243521564) (lf 221195) (lf 221195)) (node (lf 1515657) (lf 1117019165652992084) (lf 1515657) (lf 1515657)) (node (lf 7449731143) (lf 7969687071156861091852) (lf 7449731143) (lf 7449731143)) (lf 3260687)) (node (node (lf 10403094675) (lf 1035922479409578028) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 1103512759985618956) (lf 12953460881) (lf 12953460881)) (node (lf 53332287234073) (lf 8191237155624174780436) (lf 53332287234073) (lf 53332287234073)) (lf 83567715745803)) (node (node (lf 119309428007063) (lf 981884780365283382) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622837) (lf 1103503967650562116) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 891809487940616224) (lf 15504007331) (lf 15504007331)) (lf 125351842578443))) (node (node (node (lf 1335435) (lf 981868288764755992) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 119853881704520) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630151028807) (lf 7305703361494888349704) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108019663920054450) (lf 909835988728627270) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 95118293049477) (lf 1026906484464451612) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299309604) (lf 119854284488794) (lf 26391299309604) (lf 26391299309604)) (node (lf 13826097296) (lf 7969786150348663422988) (lf 13826097296) (lf 13826097296)) (lf 3178785)) (node (node (lf 117108257235091) (lf 8412580087702768582708) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140413874196) (lf 1103490770423824406) (lf 29140413874196) (lf 29140413874196)) (node (lf 51683154018330) (lf 828755799991205910) (lf 51683154018330) (lf 51683154018330)) (lf 136349911965724)) (node (node (lf 10537361555) (lf 8265123229802647207990) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 828739306377019400) (lf 1564735) (lf 1564735)) (node (lf 60480052543526) (lf 999917870841004064) (lf 60480052543526) (lf 60480052543526)) (lf 702645109585575960))) (node (node (node (lf 4630814725) (lf 6641602571436743295004) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 16643915848) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 7453367386077380771848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9445854497302812229816) (lf 8191246189211708604484) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187975) (lf 864785691287486508) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 136354743533668) (lf 3288719403) (lf 3288719403)) (node (lf 48384216547396) (lf 8781559983183671934988) (lf 48384216547396) (lf 48384216547396)) (lf 3326251)) (node (node (lf 7822230220957885309074) (lf 8486421107193269551156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34088551858198) (lf 1103500666968145956) (lf 34088551858198) (lf 34088551858198)) (node (lf 778331) (lf 7969876227838769135638) (lf 778331) (lf 778331)) (lf 954862086109429812)) (node (node (lf 86322065875085) (lf 100063075188790) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 6493929528659879837704) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892581) (lf 828755801064947750) (lf 1892581) (lf 1892581)) (lf 1116987275788779544))) (node (node (node (lf 581639) (lf 8412535038512355262492) (lf 581639) (lf 581639)) (node (lf 12416508069) (lf 8265123246295321624660) (lf 12416508069) (lf 12416508069)) (node (lf 13758980293) (lf 828743704692031500) (lf 13758980293) (lf 13758980293)) (lf 3227907)) (node (node (lf 2214731789) (lf 8265096202707324796972) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 1103489669972656136) (lf 16040452267) (lf 16040452267)) (node (lf 6376022039) (lf 1071938082556870676) (lf 6376022039) (lf 6376022039)) (lf 3342667)) (node (node (lf 1253401) (lf 8486511179185817124916) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 1103486374122078256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321433) (lf 999900282681540634) (lf 15101321433) (lf 15101321433)) (lf 125353654517832)) (node (node (lf 6375858207) (lf 954868681635692608) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 792708304429383688) (lf 13356277955) (lf 13356277955)) (node (lf 7584211051) (lf 8191327237512327004198) (lf 7584211051) (lf 7584211051)) (lf 8412535036313332006936)))) (node (node (node (node (lf 548899) (lf 8043699234030272217112) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 136352327614528) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 7231871349203642138632) (lf 125908377182403) (lf 125908377182403)) (node (lf 679987) (lf 7969885249331675054128) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 954848890426392604) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 8412724223781565628506) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 101164465258508) (lf 1827023) (lf 1827023)) (lf 3227925)) (node (node (lf 12013723795) (lf 136350985486380) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 1103478675661520916) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930329) (lf 101165136347158) (lf 136904298930329) (lf 136904298930329)) (lf 1026904287253135384)) (node (node (lf 972861642219094152) (lf 100063074910262) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 136902151184537) (lf 1103500669518282826) (lf 136902151184537) (lf 136902151184537)) (node (lf 6778798116) (lf 108863999754272) (lf 6778798116) (lf 6778798116)) (lf 7517061131))) (node (node (node (lf 1597603) (lf 8486511163792654336024) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 1035951066443415624) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035941177349128326) (lf 855785093397463048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007221) (lf 972888582535184458) (lf 2007221) (lf 2007221))) (node (node (lf 6346382602072256233604) (lf 136349911695388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1026943867457142880) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 972878683977744396) (lf 1728595) (lf 1728595)) (lf 3178789)) (node (node (lf 86321931657349) (lf 918833285130944564) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557064724) (lf 134701314785312) (lf 3557064724) (lf 3557064724)) (node (lf 120410684874907) (lf 7969786155846221561878) (lf 120410684874907) (lf 120410684874907)) (lf 819749693805658123)) (node (node (lf 14698111123) (lf 981884781841825846) (lf 14698111123) (lf 14698111123)) (node (lf 4362592287) (lf 7969624018563054534664) (lf 4362592287) (lf 4362592287)) (node (lf 16040911047) (lf 7969759141945038684196) (lf 16040911047) (lf 16040911047)) (lf 8486204919017992585240))) (node (node (node (lf 13221568645) (lf 6715425576528734748700) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199971) (lf 1117009269511323724) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410282221763) (lf 7969885227341442498568) (lf 120410282221763) (lf 120410282221763)) (node (lf 17181868268) (lf 8781623065464292442182) (lf 17181868268) (lf 17181868268))) (node (node (lf 1302667) (lf 918828887084433452) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 136354877800550) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 7231799298206673846292) (lf 119311307530437) (lf 119311307530437)) (lf 3309887)) (node (node (lf 1237015) (lf 8412670159695316156468) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 134702523793446) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269373646) (lf 7969885235038023893014) (lf 123160269373646) (lf 123160269373646)) (lf 98963563118603)) (node (node (lf 86321998758028) (lf 1026926274868215872) (lf 86321998758028) (lf 86321998758028)) (node (lf 141300197744825) (lf 7305586267904576503816) (lf 141300197744825) (lf 141300197744825)) (node (lf 61030076801099) (lf 882806693175001126) (lf 61030076801099) (lf 61030076801099)) (lf 7822230218754297856024))) (node (node (node (lf 1630343) (lf 7822284264148849655836) (lf 1630343) (lf 1630343)) (node (lf 12416508041) (lf 981901274516242516) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 7453151215494289850380) (lf 112713566560397) (lf 112713566560397)) (lf 3227913)) (node (node (lf 3288604689) (lf 954857686519414828) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1103503963624030216) (lf 1450033) (lf 1450033)) (node (lf 48384015122454) (lf 7969741118750436147220) (lf 48384015122454) (lf 48384015122454)) (lf 3187075)) (node (node (lf 18143619768329) (lf 8486529193584326639668) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 1103503966308384816) (lf 101717107974297) (lf 101717107974297)) (node (lf 140752589668568) (lf 765702099425329184) (lf 140752589668568) (lf 140752589668568)) (lf 16644104264)) (node (node (lf 12819095703) (lf 8486484164185122619456) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 891787497707929608) (lf 13624729795) (lf 13624729795)) (node (lf 7449960551) (lf 882806693443436586) (lf 7449960551) (lf 7449960551)) (lf 7822284261949826400280)))) (node (node (node (node (lf 1204357) (lf 8265096191712208519192) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 136353132675144) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8191102041038283653128) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007251) (lf 882809992917844030) (lf 2007251) (lf 2007251))) (node (node (lf 42334217805837) (lf 8486484144393913319452) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234467) (lf 1117015867520712794) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 999876089398689804) (lf 16040714443) (lf 16040714443)) (lf 3277079)) (node (node (lf 29139004465171) (lf 8412535051706494795828) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 1103490770289606676) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007576) (lf 828752501456273430) (lf 136354476007576) (lf 136354476007576)) (lf 774704900767711243)) (node (node (lf 972878684850651272) (lf 1117004869988352054) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819259547) (lf 1103512765085892696) (lf 12819259547) (lf 12819259547)) (node (lf 15906676933) (lf 891817184522125344) (lf 15906676933) (lf 15906676933)) (lf 16644137066))) (node (node (node (lf 1409359877) (lf 8486529178191163850776) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 1035953265466703944) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 972878683709308936) (lf 48933166964805) (lf 48933166964805)) (node (lf 136356019617974) (lf 1071978769453793374) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 385041) (lf 1116991675177533484) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 1035951067114553440) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 7969849200743446724620) (lf 14698586323) (lf 14698586323)) (lf 3211559)) (node (node (lf 117108257235077) (lf 1026919677798449204) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476296319140) (lf 134705073340448) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 120410617757850) (lf 972878684648833046) (lf 120410617757850) (lf 120410617757850)) (lf 1026915282369413164)) (node (node (lf 18143888236557) (lf 1008906379203444790) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 666607513789169672) (lf 12953575607) (lf 12953575607)) (node (lf 131407143526599) (lf 972878685588357156) (lf 131407143526599) (lf 131407143526599)) (lf 6641602569237720039448))) (node (node (node (lf 11074183301) (lf 8043591149838238384156) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 1026932872743518284) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982156300426) (lf 8191327221019652587528) (lf 981897982156300426) (lf 981897982156300426)) (lf 770110)) (node (node (lf 1433735) (lf 1035922479140896812) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 1103464381204840456) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109380) (lf 828747003763834900) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3342661)) (node (node (lf 84022336846697872777953286) (lf 1117009267900710964) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 1103500667102363686) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269275294) (lf 738675003700281370) (lf 123160269275294) (lf 123160269275294)) (lf 105562176553024)) (node (node (lf 2214846487) (lf 8412634137495366893632) (lf 2214846487) (lf 2214846487)) (node (lf 140750441922744) (lf 693629111553441800) (lf 140750441922744) (lf 140750441922744)) (node (lf 60480320782378) (lf 999900283486847014) (lf 60480320782378) (lf 60480320782378)) (lf 8486313005409049673752))) (node (node (node (lf 9739988966106397196292) (lf 864776897878818844) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 1008922871877861460) (lf 11879620745) (lf 11879620745)) (node (lf 15906480269) (lf 828744804203675660) (lf 15906480269) (lf 15906480269)) (lf 3195149)) (node (node (lf 1187977) (lf 981879283881033772) (lf 1187977) (lf 1187977)) (node (lf 62126769446929) (lf 1103472078054785036) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973385289) (lf 882806691967041556) (lf 5973385289) (lf 5973385289)) (lf 112159246352395)) (node (node (lf 48930482233365) (lf 1035926877858742324) (lf 48930482233365) (lf 48930482233365)) (node (lf 136902151184567) (lf 134703731900490) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778806339) (lf 891802890870751264) (lf 6778806339) (lf 6778806339)) (lf 1008922871206674443)) (node (node (lf 18144022470681) (lf 8412724209487914467392) (lf 18144022470681) (lf 18144022470681)) (node (lf 15235375299) (lf 6125057697579801018376) (lf 15235375299) (lf 15235375299)) (node (lf 7449927727) (lf 1071957877793341482) (lf 7449927727) (lf 7449927727)) (lf 8486367048604578218008)))) (node (node (node (node (lf 1204359) (lf 954846691403137048) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 116555346772040) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 8191120055436793167880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023603) (lf 909834889216999492) (lf 2023603) (lf 2023603))) (node (node (lf 112709673787525) (lf 8486511165991677591580) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 1117018066544001114) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101190349) (lf 7305658327697637818380) (lf 15101190349) (lf 15101190349)) (lf 3244315)) (node (node (lf 29139004465157) (lf 1116992775226048564) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 1103473178237517846) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 828753600967917590) (lf 52232909840411) (lf 52232909840411)) (lf 918820090991050763)) (node (node (lf 10404368998033136959498) (lf 8486457137089800208438) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752142490) (lf 5682227753418909384712) (lf 12752142490) (lf 12752142490)) (node (lf 1892455) (lf 909835981346619424) (lf 1892455) (lf 1892455)) (lf 16644137072))) (node (node (node (lf 2483134469) (lf 1117019161626460184) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 126450951569480) (lf 12148056197) (lf 12148056197)) (node (lf 48383411142724) (lf 7305766411889671651336) (lf 48383411142724) (lf 48383411142724)) (node (lf 16712130745) (lf 8191246185913173721150) (lf 16712130745) (lf 16712130745))) (node (node (lf 647199) (lf 8264961094718503436332) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 136354475147360) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 7453376395475658784780) (lf 14698569875) (lf 14698569875)) (lf 3162411)) (node (node (lf 117110136348821) (lf 136351522029620) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296204436) (lf 1103486373316771876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338139) (lf 7305766419586253045782) (lf 6510338139) (lf 6510338139)) (lf 136350985674796)) (node (node (lf 17594132414484) (lf 1026920778115612726) (lf 17594132414484) (lf 17594132414484)) (node (lf 12819292335) (lf 8191020976244990836744) (lf 12819292335) (lf 12819292335)) (node (lf 135805726941351) (lf 7969876235535350530084) (lf 135805726941351) (lf 135805726941351)) (lf 8412490000317058220056))) (node (node (node (lf 1105927) (lf 1116991674103791644) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 1117019165116121164) (lf 15503515811) (lf 15503515811)) (node (lf 5167988804) (lf 6051198665889813790732) (lf 5167988804) (lf 5167988804)) (lf 141303889002688)) (node (node (lf 1695919) (lf 8412634126500250615852) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1103475376321282056) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070629994644) (lf 101165002129428) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162443)) (node (node (lf 711652314142883974) (lf 981883681927544884) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7010591510958326464662) (lf 1103489672254357546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510329944) (lf 828753601236353050) (lf 6510329944) (lf 6510329944)) (lf 136352327852096)) (node (node (lf 4228112411) (lf 8265096213702441074752) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 7969687068957837836296) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 7969876236634862157862) (lf 15906480301) (lf 15906480301)) (lf 819738699897421848))) (node (node (node (lf 10268778629) (lf 85769423749148) (lf 10268778629) (lf 10268778629)) (node (lf 1351817) (lf 1026937270790029396) (lf 1351817) (lf 1351817)) (node (lf 5302214727) (lf 6051225687487578062860) (lf 5302214727) (lf 5302214727)) (lf 3326221)) (node (node (lf 1812111379) (lf 1008900881645305900) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1103489670241091596) (lf 11879702701) (lf 11879702701)) (node (lf 5973286937) (lf 1071957876316946452) (lf 5973286937) (lf 5973286937)) (lf 774702707851493400)) (node (node (lf 101715094462613) (lf 136351522357300) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 1103489673596534846) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 882796790993436704) (lf 15504023779) (lf 15504023779)) (lf 123152819290123)) (node (node (lf 53328528777241) (lf 8486529200181396406336) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505150531) (lf 7010501413119470108680) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407076245678) (lf 891813893100847152) (lf 131407076245678) (lf 131407076245678)) (lf 918817891968155672))))))
set_option maxRecDepth 524288 in
private def p29323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94a04ec08501390a3e044828e833b021c0ce419f810e067a215c0670855026604280988893022c224425980ca096212bc06504ad055e0318156888f022c223409b810a026a149c08905250a46044829080231bb400846b38dda1aca347c6ed0d1d1a0637786808cc31bbc33046d38dde1b7a368c6d10dad1ab637586ac8ccb1bc433246b18de21b4a333c6f10d61004633380108ccb199400846618cc2004278ec0eb00c23c72766c0651d993ba608180631dd13dbe0ea8f6e895b02442564e6780de399a785c0f71cd9114e049845281670234059433b8c5e0cea19ec62f06791156049845484cb01b4132429b81220a6a26cc62d09b10576035815c82cb01ac0b240b1811a02c2057c08d015d02d604680b482bf01ac0af459d8c56167226fc62d09bd136e31684da89af18b426b44dd8c5a137219cc62f06710cfe317833e866f18bc19b46478c52191a089c08f022506c604781b0886301bc218443380de10ca0bfc17f1e153a0e3178e829cfb0fbc73e4f7785da3c327bac5db0c9d3dce0bf8f6c9ee305ec1044f1d9e3a01da7b7c08701fe06d40cd4f6d820a058603581609ed711d42534f698a86194a764c0ed1d91058e03581628d970b2c07783c705f11b0636586c09ecf197472f4f658b36107221ac06f08693d8e32285168d7b03342ab46a38d461af2373c6d10dcd1a6e377869a9ec3021407482a5007e02627afc0fd02d2055a7aec02d002e107a735c04f1cd53b2e17386008a4314843084687854a03a4765425580ca0952041c0690105030e34380c29eb703e424680e09eb312d47324f57896218427aac0f91ea7123c0704eef9dde02727a8c30101c13d3e14183d69e9b0f1c10346d98db219aa367c4910d9d3d2e1bc83609e93116c2534f478af21752225c3e508953d162f38ed49de33bc40614ecd859e3b32370c6f10dc13d0e04882db01c1115e049845688b3024c22c4f418a76195a79fc06d05ba038279ec49d0bf93cee24785589e73123c2b385549e6f0d0c0014f358b9e1842799c03501393cc617685fc9e5f0b9c2fe468b8d16030a225c5d108951a0634080c29d9f3b3c12a4f2d81ba036c2fe4f2b80c23caa03ec06100f93cae01c80769e5305bc07582c900053c9e2cf86009dbf018477546e9878e0bf2001c06100061ba435e8253001a001476f400380c219cc34c80029de33bc412b4ee38022030c77186649e4b04147904f2381be12aa790c06b03e2057a1dac1df010e0ed236ac6ed0da93c7e10a82be9e17041478546cf85c217f21dac3b503361b3c351c6e90d453bbe77780c28d071a0c0614f1d9e0e081a78dc66f0cf13c6625a86c58a7a1492146c089051919f636286e90cf91a2634480c29e2f150432b4f1585da3c4e24885fc8d1b1a34378866c9e23151c47d4f0f8b5e1802786c49101c11ad607886b49e1701ac0f7834f02b91afe37786be9e13084c2d182588d731bb435c4f078d5619be376866e9d9301947644a0d940e17a45064ec9806e01da33bc6f10ced0bee76482fa9def022403282131dee0a3c35b8f058de21b02778cef10d713c0e0328ef69213179c4844f0183aa06dc77fc0c301363bbe34086ef0ce91ad60468049015d19a6024804b039d198e35a86bd0cc619a433586dd1ddd1a1634280c29ddf3bbc03d4efd818610ac34286db8dda1b6a77dc1ef00d60d3c0b14ef98d7a1ba436e4ef784260952485c0e1004a057a484c9090bde242a001c0770006055a77ac09905f219dc365c6f10d953bce049848b01c116ae2d580c28d2b1bb434a4a0d941a17bc5044ef18dda1a122d5c6870b56055a366c6690d993bbe003842a8d231bbc3484eed80c600e4075816f1dd701dc763c0c31d8e19aa350c6eb0d413b6e76d86b49dd307740ab4ee78dde1ad234ec6f10d393b9624a85588db31bbc36c4ee38de21a0a770c6a704111a5e34b86eb0d753b7e0ab80771dbb1a4476dc6ef0cd53b663548ed78de21a3276ac3a70ca93b4e33486bc9da315d42e94ecf8d7a030c33486889d9b084c1294ecb85f23b2606186c91d8f1bbc3404ec584f20f6a761c2411d113b0618383da864f045411283269d7318bc75c4ebf85de0f2275ec4b109913aee21484ea9d730c4c19c4eb78c6618a432d83770c8d3ad610285609d6739fc0184eb182623abe314831507120ce2756c13303953aae25a85249d5308041e54ea78c5a0c5409c83389d4b13ec2148e4e9d47054c1a34ea18cb618a41c686469d3f0e7c1d0832105353a763138e9b805600b42c44e998146073274bc4fd1d2b054c27644ad85c60a6a251c4a3019a12b2749c3ab06893a4627b8e8f8962131a746c017005a106a10bc217042a0e8a745c39f0746024410a82e5053539ce1f78e729d1318bc1bf83369d0f04140a14e85819203342a8442d80de10b22d5c6eb0d2d10be21785ab0b66189a741c315066d3a0606980d9006139fe10b82190c4d39f60378493085939ee24e80e09cf3042c2604e77820a051273ac48f095539ce049849308a539c62b5864e9cdf19743274e6981260fa47344553891a01bc1f3842e8a9f154c06e854e9cdb12342554e6b80d203dc0414e6988ce122c2294e67891a10b2732c4450a45398e22285d69cc3185c72fc5df0c9d14a622285288227044c0d84e5d897212ec0184e5b85e6182272cc53d096a148a72bc2f3054d) (ReplayFast.packedGroup 6 0x337c0b58d0ea24b05bc6c951238756195a38cc1ab03951c0e38c8702a24301bc03580691a6a30cc88fc16f1b1d447638884290e09446e2af870aa233036488bc0c70955445608e9050a2270b2476746638cc60952888c6210c4a088a887c31b073d4436107910b85ae0952884c4d70291441e02480f10105136e00d8023005200bc72e84daa20b3a0421a5103893610d2300c0cd01961802880c2cd01d21a1287fc51f033d43f603181e50d1143ee1fb8626a1f3031c06283e900b200c2739c52d1ce509661678258a1ef04440b2488b86e60f5a3a3c15f06d11c8639087470f5a047444547478232048440c47218faa216408d894e8e071bf438481210e051c663a38719023a1c823a3c11b02321d1a485c06b121543d631990f386f6191a878c40521df15d42c650ed86de3ae2875c5230c16174a874c1cd0396014405950e78ae61632872c56d09ad438e18c812d0679148e29f8522857f177c05682bea1c30eac1e550df8a1640a286ec3d521b70bbc30250d99816373c21c8dd0a1af371c6e985d11bb1435632d850d0c8d434e08d90b2a1a315e430850cf8126023c29a50cd82a634e2865c0d3018a12aa864c4fd0ac1431e203858c99af337c66b81b718cd431618690bea1870c3419550c1811a023c0e750bf82320caa85eccdd036e317a85dc4450ba542e628190a0a16f04540e750b58126023c85550b3896213e426450b182420caa857c115065542b622285d8a15712dc29b45a98b52189a854c5750b1d3996259853f1cc9429e13b83daa14b18bc32750a3811a023c0e650a18966132284fc1b919293b7676e815684430154059421f843e0884313509d8c4e08841d1509b8aae0324254466180ca083c330509981161204340509785aa079c342509581d203bc5d05093841e08ba848c051211f03cc15780b2a11b11b4327508b893610ca844c48d094d01360268082a10f10142c9508589661492841c5750b21420617983c8a0ff147c223507d80ae052283dc5d1089141e6350867b0135066e0ee8103033541de7bd8678a0eb3c6c04c4f8d808a3e32839c09105ca0382838c0ed00ed1a3621e84c500f21a34091506f8cca19b2836c2a104260a32835c05b006141a62c290678c6a189a360c2c705f21b041465065858e084414f828ea0c707a40868164a06f124c81b50618c660dc4323505f812e119282ec5d520b70e9c82cc28b0739415e1cb8fba856f0adc07980b2a0ab0edc18d839ca0a73d541ed5051896213d4264504f8ae6163a826c50f0add412e18183daa0930e1c19c504782620ce2822c239066d410e09c83810671053632d864e828f053400b8146a083179c32a503f85ca0f0a81ec54b08a940ee25b84d68f1b1424814478b811602243c590150f1940e61c78646a06f0fbc21a50358ade0f6c7aa83d6a06710147485031810a0224210c22b0555106620c801b084140be23584a2a05b03d4059502b8a7e1582814c4b709b1409e1fd8462a04b0c541d15023896e1372804c08501124022810c3150679407e05681d0a03b06ac0e7501b8a76194a80cc30d07560d1a80bc4110b3940562f385d6a02706ac29945278a7e149a808c13d09b9403e2c185810061403625b8530a01704fc19e500985e60aa2803c38b07b54016316864ea007085414d5001811602142304fff811602247fc4ffd86060f527fdc087010a070610081c09ff315d42ec46dd80ca1b7436d8ed300131a1400482549fef022c24186809feb3a64070808d03993fce02a80b08db310ac36c807a9fe306ec04c4fef81d211740208eee9fdb00ec21c842b0db201e2703cfeb1c1e10f47034feb887210ec7044fe9809202c27f3c5df08f53f9629581129fc7033406585fc9e3b0f1c0ec8f1c9fc30de40b24fdf83c60d0c0ab4fdd81be129a7edc1ef02bd3f6628d85509faf159c2dec48f0aad16de2db85bd0c4d3f5628d85589fa70b7c18443f387e60fc43134f81856e3e027e8c53d04113f3e1078f2b1db6094a7e6c313066d3f2e03581ef01c13f2678d809a9f8f07c40ae4fc58ae616427e1c0e51f8300d403b4fbf85a61a127dec0df09493eee1e18fb986360e8a7dbc3bb01c13d5616f81f31ea93ed60f98e7a9f6704140b24f7783de01ac7bb4fb182be3ebe016842c9f5b082404d86770d513eae1f6841e9f5312747c54e7b85da39ea7d3c49908653e9634786789f4707bc7804fa18ab612aa7cfcf0704113e761f38f9b893210b233ec0ef037600f433e4f99891a3e4a33ec2a10cf93e5e24684a49f2b0ae43274f9387ce10b27c8c02f08393b863408ee09f1f00ac1254f8d898a048a7c5c2ed0bfd3e261e283c29f0f07bc0b14f859cfe092a7c1c62f0c520e4a7c0c47701653dfe0f7810502b93df60028f7b8cde01da7bcc0f508ea02ca7afc59b1eb70f9c20f467d813219f414743ed87da0fac3134ee980ee3b747744f3385da0f0a794c30d06513c26074803f054a3bd2780c10502bd0d9e35c825286bf0d7c30f83669df3095c77c842a9deb021477a4687810a1a1a777c0851ddd3b3e0328ece9de301947784ef781ce3c02217c06f085d198e03386629ddb075c77646e985961ba2225c08b08951bc60338f088ddf075c7af46ed80de3d6a375c1d71e511b7e0428f328daf0b3c77b407b80c201ea03bc06100ed01e603080788337021c0cd425380ca)) (q (ReplayFast.packedGroup 6 0x1bc05f87110dfe38a2388c06f017e01ac21d8710962b02fc037806b00d22c5462784e917a12c5605f806f00d601a427084e3179d1ca605f806f00d601a4141872900de01ac37f8e290e23138c69a46ff80d610ec2748d36817f446458a86ff0e22301421c843b185a02fc8b08da785063882602c6ff0e22446458a8c049aab084c7674c5584560cba602c439087630b405f8c04985b307c5c24c05887610e406c80d7018e01b4035805f0042193c5c38d471bbe3fac68680ed0592366c2538e4b03ae116c2ef847708fe0a6c65d8c2d1bf51c4e1678f028e231bfc58a806b00de1c446a78da102de03ac714914f0e26391401d807700d601bc6a78da103ae05bc075806d1bc6035c06a86710d5a082c1e282831c1e1bac1e38341078638f2389c71107f610fa388d119162a1bfc05f80d901ae01bc0358069180a065489087130e2a191c31885ff0e2217a47164b8781b2031c5c34c058dfe10f488c8b15017e453c0378c051b3231541418e0698ab01bc0358d4503ae05bc0758b8300da377406380d9094e1bac1a083431c7231541e2820b0c9e1aac23b866f1f8232e262ac06f00da37741648b83018e0364253845b01ae035402f80211e6639243278d0d0bbe11dc721829b1972120c6fc8c2d806a3dd2602c0c701b2129c88c8b150dfe02fc60f915e980303b4037806d1b56327c01c872d854a41dc36f40bf80de02fc600872d0ad60a0c7084c01887615ac3afce330506384a05fc0d9018e01b4035805f01da02fc21c843b0ebe15ac7198e4d1aaa09f42538dc51b4e116c23a803903ae109c664475f8ad6379a05fc06f00da1cb405f856b1bc91cb62b58e2a817f02fc164875f01da01bc396827d1b851cb60b9872d17f3078c79b472d8cb2197406b80d500de1cb41e183790e2902fe164875f01da196432e80d701aa01bc05f8bf91b4205cc7e7834106860f0c3964bf985921bec776475f80de01ac2b58d50817f0b2407686590cba02fc6008bf90ebd300632e80d701aa01bc6008da102e63cdc7e7872d06820f0a600c06f00d6344a5fcc2c901da197406b80d500de01ac1e3872d07860d043758fcf02f6353a396c56b1c7d1bfe58a806f00d601a437f872998662f242728c368dff1bfc8ae4227844e3b3a37fd119162a44c403580690e5a09f462a86ff17a22fcc6028c4903ae011c1418c2b01de1ca473844278592083c1528eef013a109c33c86b904a91ca60368069182a0b240378c4f08b6035c02f80211a1a177c23b8c5305362ebc23f8c2c8dff446458a91310e5a315413e856b01ae01bc0358069004230045e78bef02e20a0c613864f0bbe11dc14d8bab17f21bfc1c28728980301ac0348437179a2fb40eb8283184a03bc738806900da303c1648c0108b6035c02f80211a1a177c23b8c4705362ea423f8bf9007e3bba62ac06f00d22bb4574843715cd30b65fc8eee980f01b403482c9058e301a396cc1f08e6446458a8e7122611ca6394837921861cb25fcc2a1054a2fe260fc023002618b4315841e970f11cc2534b15a2322c540348b870ace15b461c8bf500d2307c1418c2c983f01ac0348bd303ae03bc06c80c7094e062c0348aef1c16312c327845b00d201b460b82c900de314406b805f004234342ef847718aa0a6c5d8847f183e01047bac2a11ddd382e26a915509aa44da6f6d0a5003e004c8028148971b06ac8874b87a2322c545c38439171a142c284806f00d6159c6a88da31b8305bc38a4d0d81b2031c668c469094d2e3621c80d9018e01bc03585670ada38ac6a88da3171a062c0b787090c9e101425385db0e192e1e88c8b150ace33442b68b870a16142438a4cbd8506382a5c3c0d901ae031c00f8013004234345c38e23031605243278335094e11dc2ef8dc1197a1bfc14d8283054a0a8c6f64d0d8046004c20f841b1a1718ac7ba4cd18046004c66884d5083e106c683c62b0bb634162b6864e99a301ac2b38d4902de36725dfc5671c452eee3228714962b01a40378b151776342c0358cd101b2031c88c85671a12063c0b9843d1a0613dc38a87090f1a34347b5806f19b2338c0e4915b18d92c5688c8bbf087210ec58a80d901aa01ac03485671a0a334c672818f02de447468390290ab1343606c80d5018e007c0d88f6b03a1341e01180130b8e107a58acb151a1a341c2b69161a2ba457e239864ea2bb036406384a6a2b706dc37e4bbf80d22efc88c806900d62ecc2728567177945662b39118a2af0a947775155803e004c85281489def021c77b51538dc21ada8a8c2d51e6d453e27d855e962b008c009862d0c56107c58a514d806a3baa8a5cd3302de36327d2d0770135356e0dd8fa49907320c6ad81b91925320e0dd81b519054526037806b1a2605ac67151478a5a15528a2c4dd096e15428a1c20f222545061f28446a27f12cc2634bd7868616aa5dacb9f176e2e6c0db8bb4973f2e7c5d081b917ad2e7e0dd81b5173d44f611585929f4b026c7d281228db3003c00286d8a2770e9c78b512980d601a48945139874e195a89bc0230026165c20f51358bba193a899c16f1b410946795866b04a21a027f6c3df1fd935e668e8c0502de35e2898c06f00d601a462b8bd309ca3142897c5e90ca544b661b8171179144a68939129177201ac034912b82d22f22894c06b224e01a45f45127a24e05bc0ba8ccca24f) (ReplayFast.packedGroup 6 0x31c7b54bbf977e03ac07280bf0872036406384a7191e11d46c64bbf800600dc03b8c07177d304671b8e310ba237d2603c66b0d2219b40018037017e10ec08a806d00d601a402f818d0de630446c88d371baa300437781d701fa38bc23f83e5180e1992608c06900060454035818d183e19b433b80bf006e10ec06c80c7170e3414252845b08ea306c608853b2235306e6878bc318ed30460348003022a01ac0c686f3017e30442748d929823000c07e866b0d2219b401b80bf00da017c37781d7084613a421286651bae301e1278680977f02fc21c843b00d63884699911909d22efa600c02300262fe62338e692052106a359c2a5041e0b247848bef078a19e435986b92126094c192834107252fbe1528098965707940ab4b27859203b45fc43fd84fa0cf2123c2f3079902fe03782471b1e02fc1418d8685f3078c8a840bf800601bc03582471a2603f40368d811b1e045405f91491d920b2433586bf0d223f7c6cb83fd05f2324c641839920da361217cc003017e091c0378d8f07fa06cc0358d1301fa04548a4806d1b023b2433586911fbe19cc36682c901da031c00980af053a0f2c17c43fd80de01ac68980fd022a45240368d811d9219ac3368ed70cee03b401b812309862c9c6cc840107fa026c649827d1aee198404586f708d6367a593c06f0046004c20d845b08ea026c64941f983f20be2386cec905923b1a37dc1d701d6340a123c6fb03ae01ac03781db1aa22c9c05f800302ea01a408a91191ce2159c123818f17ee1bf60e886fc8df7036406384ab017e000c0ba80eb006e1bec384cf7b0d551bee2ad80bf000605d40758209048f01bc00180bf048e06ec0358c7b01fa01b464f8cad02ea03ac01b8709170e32e421e8cc10c8a343413e8cbf00ee326437d83e10cc219aa384c06b00de31ec5808e710c9e330c2b684e31981091e0da81b302ea01bc06a80c700d6007c00980b108ea11dc59581b1048e2e0c6a28e711806391c2718e44848f031c00980b108d601bc21e82470c2e2e2c381c5670a61091e0638013016211dc2358475015e045403580691ce2300c298818f09be18943818709067a1014123870c965701bc5958d69180610f46b54bc383762f0a5e7c089042619925e1c0e701352eae347869e973b12c42754b1783763eb205fc00300d201bc0358bcf22322fbc0b480fd022a036406384a708b602fc627818f09ee1c2426f847517562c5601e80e71ab502fe001806900de30cc034806f0ace31442b6806b179e075c0368c1115d20a0c61380ef1806193c5d5803d180101d631084dc8007036488b8075017e01bc034800317de1c46034806b09d22f02001c075017e000c034806f186601ac3884003962e01d458a8003017e2f0c5ce806f00d231146018bab0082039c0ed856d1802193a601c56d17ee193a600c0d901ae031c037806900be0084253845b0bbe11a414d8c4d183612041678eef05420a8c613827518052fde06c80c708ee129a5cec0bf162a01d45fb8b1703b6036406384a708ee2e725fbc00300ea34145e1c069003e004c317862d15aa062c0a44b9d89d22d5606c80c700d601a402f8bcd173a010407384a704fa0a0c22d8bc3084e2f1a58bc075162a000c05f806f00da01ac0348c1118162f14607848503ca15b45f1871580d201b456e80d901ae031c02f80210c9e129c13e828308b6177c23b8bf718120a6c5d1804701de301c8ab407580060364063806f00da01ac03a87151ba233b46918b5503163d8c2b68d8102de193c253827d0506116c23b8c011b951c5603a800300de1c5488c856d162e2dd43274b178ada01bc6908b170c9d34860c58dec9a370d0c3754d0382de3e7c03b471580ea1c546818213041e036406b80c700de0084253827d0bbe0a6c6d647158e2a00ec03a80bf01b2035c063806f00d6017c0108d351a1a07942538e272242363c2ef808b090203ac14d8df1059e3baa68cc66b00ed340e00186450e2a00ec03a80bf01b2035c063806f00d6008413e82831a1a129c22d85df0bb611dc14d85cd0df6167c6818d2d1b0e37a470681e501d60b3c2408ece9a0701bc03580ed0592095435b8ee71da619dc33580771a06346c6678c7a9a0743f40b784811b3d333e152809c8e2b01d458a800300de36640378e1d0c8a340c0c5806b1b82351203acb1500d610e438a914b0e2a10e458a806b00ea333c0b78ce080eb000c88c856d22ba1c5403a807302ce10e458a80bf1bca116c036806b00be348468881db1bda11dc63c827d050634642138d2a8e2b02fc0018b15087213a40358d33199e19140c587149bcb13a405f4ddd80d601a40ed81e51781370e10782529b5717a42d24d4d8bd230161d58654962b2e1c60f80030e53341488c471189d22f2237fc4391c41000e39480bf01b2031c035805f162a1bfc001843908761c446028d2f1a8e03b413e8d1d094e345401c845b08ea076c2138c7c980b02fc27480028e2301b403584e91a49000e05f806f00da01ac0018de309c6348a001c0bf0e522c5437f80d9018e01bc035805f0006353c696843d01da0b246a2827d094e346c6898467007205ec0ed8d4d00ee42643354003817e1ca4037800309c6383a001cb1500de000c0b9913280070b2458a80ed017e079488c853b00063cdc1a084e300de38f42b780d701aa19741e146ff962a))) (q (q (ReplayFast.packedGroup 6 0x12548a34441806e41c2213c1ef078510962fc80df0bf50d9e33386b6849f0154057415189f213f453d40bf809e020a02fc30d0c2100262d1910a8007017c00480bf000601ac0a8843b0872351c0348c0718fa04540c78d15037605d437e415180d601a45e88437179a2e1c88c815109c22f4a0abc6590c9d0546035806915ae39c202fc05f223103560dd8bee80bf002405f800300be10e406a80370ace15b42ad806b01b2031c3278c03170e34446a48c7901d605d40ed8f49162d03560358c1f1649017e03580690012093c05f8ad71a0a159c035806917a637745e0806d178a2e1c5fb8b548013446400180d502d602fc21c81510cc2093c036805f0ace055c1b38de100121c321b3c4e9017d055e2748d9c81ab03543308003049e02fc0ab81691ec601a42b3871082a305441b3800282a319841fd84f30882198400180bf049e05440368c07050610942b3915d09d2116c6c18d8b192e03b43484425800602fc127866101aa054427985650e15054660f80d9018e01b4034805f02d62f8c5c38c0705062e845f3803d212a3414252845b02a1108e01e8b1686cf05a40abc0d50cc22eec127415182a22efa011c0d9004611b422a4151841e0b2466784270cf205441b340d5817e000c12786610d2a1a4c21180d507f6059c600845b050600f427980fd00da01a40ab8be31826039c5e1847f07ca356c33a86d3227e111a0abc09500d2017c0ab8be717e24254164847f07ca10940f2915917e9109602f8157007a025404280fd00d216ac21283430cee2f3c5f5809b17ca0e645cf4157807a02140eb80e702ae2f0a06ac0d901aa01b4034805f180e30045d68ba11746116c045847f07ca075c1418ba501de0b2421284e90dc22ec422386f38ace3f62211c6930de619820abc677084a030421181568def14b40d846f388ce3002349c6950cc2000c05f8c450d2644640b386f30ab6159c37b83df008a45740eb806908b611ac38a80b9090a2c5c5d8471580da01a402f87151812055c5d2471583ae01a40778b17184d1bde03484e918951bce0348ad91a1a1ca2349c0bf0cc21a5437b8c45049e059c00180fd00da01a402f8715175211fc1f28693181e2fb46128c3d0592075c0778bd68d2703f4036806900be01143798be317d63f7c3498665041e2efe13e8be08de7011407e806d00d2017c3798c2318123f7c3498665041e09f45fd46f383ae011408a80d901aa01b4034805f01de2efc6068645078e0b2c37984e90416305c2ad91450a212efe07781d701fa01a402f82c90d0a16ac0088343041e09f45ff4ba980da01a402f8bf1182630a462081d701de0b241e386f30416156c88c4715817e198434a86f7188a000c07e806d00d2017c38a8bf11826311c61481d707be011407782c9084a1a745e78c1d07322f740da819a8e2b02fc12786610d2a000c5df911902ce01a42b3856d0e2a075c0f28bf48e2b0f9423f806922ba116c5d487150e231c445fa471588fe1c541f2847f00d2017c0ab8c2789d22ec25d4c06d00d2017c6078bed02ae2ea25dfc0692232159c60184e915dd1be631686290a211bde5df808b01b2031c03486f708d62bac60184aa8def03640638069094a1bdc2858c030df210045734bbf8116021406c80c700d22b4c5d68d0d0e5b34142554425884a1a0a379c6a7084a1a0234ac661017e10e43798695180e036406384e91836367234ac6f3017e10e400180370cc2093c0b3806d0d2a35fc645827d180203946b6845b05061cb46bd4695849e0a0c3798661049e02fc0018bbf0d2a03940768c8c8d2b300422d816701b2031c34a84e90d22325c60dc5670955300606c80c70046004c252850b08351a46764866d0cee00dc348809c8d2b00dc07e805f191a1a5413e8d708d2303f4764866b0d223f7c3368677006e017c34a809b054206e413e8d731ade0e646ab4bbf8de602fc21c8003006e093c0b380fd00be3244072869504fa35d2379c0bf0872000c0b38661049e0364063805f0de6002425581d701d600dc0b380230026156c2b3850b177e1c3420d845b162e13a41418ca8977f301c386c4e919791bce07580bf0872000c01b81670cc201b488c85670a161bcc2748c071bc11bce3308567017e01b437984e91bc11bce33085670ab6075c00180bf00da008c009841b08b62c5c2748ca08013075c0758ec9059219ac3378ee7085210940044695810a083c795842320dd1986001869502d602fc034811500d6063c3798439087601b402f84250cc2377c6d38d9b1fd603ac0eb870c8cc302fc88c800301fa1a540b584e90cc210ec21c8c2d170e39c23afc1bb036a321a330c0bf087610e400181151c9a300460380bf000600dc21d824f00da379c6648e530ebe02141f28ec90cd6198413e8dc48d2b1a5427280be8d2b02fc2128bbf00d2000c08a806b031e1bcc5f9806d182a093c05f8c1b06820d0c62181d700da01a460a80d901aa017c1418c2b059203bc06186ad09d244c42ab80d701aa156c34a4c1b8de6075c03480fd00be309c2d580ef18353116141824e984f01b40348c150592306e1418c2a977f01a4001816917e5093e00181152252093a34acf890415093e06c80c7177e12aa0abc03d010a03f40eb8bc301ce19e433a869500221a041278156977f01a40358bbf179202fc2728c3709d2159c61c4c0781b2) (ReplayFast.packedGroup 6 0xbd48895175a2ea30144d351759daa43b28b9c3b706360da45d4837502bd45c62cb814ca2d745ac885516f8bce4562731c5e7088a398c82085d305160e9c30583a1033214a28b5d16b22db179c301516b957e171455b85471f3d45a6222901522cf0a2c7a2839ca2cb41541db8cbd05b60f4a8b1c5e90c05416618d9058a2c3036c0f98e9ea2bf30144cc515da2b62aaa2ecc29f0c09149e29f85270a46066430585d90cae41c61459070a2b7179c7b251598a8e194a8abd0af09b93c8e0658f22a1db18cc18d839d073e12b40d181a721d943fe04a82a8a16f143487f432d865a0aac04a90b6a2ab0454828515185e641ba8a4c3a7221d451e17986049c272eec70985db1de94516115904ea26f1044251513389e63c0a898c2a5065d44a62458456a2430e3469c511d8a7e44ba88dcaa90b8a2a8488bc5e91ec9442e55e8a930b8a2ad455d8547225d0e961ac83a4a203014405750ff8266137a87ec1ff037d43ee72389c8a1db0da45d4837d02bd43ae1158feaa1ab13740998516999f233466788c4a19b26c4859ce4711f5427e31a85870c4d426e256839ca0ef188430e90769b830c6c6e081070745425e1d1839f05ca0a6a84ac60f0a45424e3078feaa0ef098c2e15075833241c61d383a0a0df08041e64feb865a3fac2c8506d896e135c814903187d2404602c841c9fff04548614ff187f6420a7f5c3fb022a13727f4c31b077e0e727f2c22521513f7e07791429fb30eac1e44fc58c520c6c3198626997b32f414d4fc187860e7265ec58319793e7e2f786529f131004280913e9c1f09847074f8186160e727bdc02f0535370618d83a31b8206c27bac31b20aa0edc3198377095a0d827b8c3c120e53d962a086529ec718cc1bb83609e97430c4e04f378af217bc65f4f3387563c5a781c5410abd3bd60d585330c421894745859d08de073276bc63506c93b2e4dd8e4712051e9e08e87a69d931894752c5411cf744e41cf4e5585ce0e72729c2611e95393611583289c9708ac7e24e49845642a2723c22b1e51118e2038ff908c60a8c58b4e4587ea43ea721c5790bde174a709cbcd1981384618d83b7073d383e31a8ba88eab000c3aa4e0d82423072705c0f50161381e2ba90c69bf7110c7fc4df98916115260ecc1d099537d627a8ab29bdb12c46f4c407098d379e18d90689bcb15042b04de187de124c22a4ddd847a0af26e5c30d1b8b12d43084dc186360f041ce4dad908613fc5224da78b8617326cfc48b0955367631885c29b37033422c4d7b95522b445228d7b159936662a386569b2f19043274d8b891611622b2c1ff0ac9361e06e83c28f6308043d84c45871631126c2c4132021360e08381429b03000c3b7475780061d5a6bfc02d003605226bdc5e91a8935de2f78a989aeb045426441578c52055a6b5c97f1ad625b26b9c3fb21dd35c60cc81cc9adf0c2c6b44d6d83d204340d84d6b97f6258a6b4c199073d35763228be89a8b151c6a24d5b8ae6017a541ca83151135162148e50950717a45414a418bce17bc5204d2d871e0f5a695c5e70bde2ada691c5e70bde2a12690c5e70bde25da686c9b71a07151c8914c25944630945434ab9946a2a5c55c84f70a8e17bc72a47a5824204743d24ced80b6107a667c53f224533262a390cc8d8b12cc3624cc396aa06520a6c629029933060d581cc997f10a42d24cbd842a167265cc3030585290e3888a42995340545644ca18242430a64fc1210991326620a8c9784921672649ccf519fe194467e4c918c1a0caa646c8b102422a32645c5e90ca9321e112832e98f728fc27b880298f30484197474380061d0a625c5011489311e2029082988b0c0c1e9471d80061c72620c4fb143d30b609084cc985328fc4104c27860a0b0a612c5ef1d49308e1d383d8983f132460ec60f0655305e02d8f64982707c40b24c0f81d23bd206ac0ef01a9108e0738422981b02148804c098806439a603c065212d300e0758f709803123c84d467d858e19f2386c08d0e192ffe01f8cce97f7179c8754bf783c243fa5f8c03921252fbe07c908897d700f47f846e981de1ba2225c47f08951bc616986f08b5707b42d546f783da1bda5e1c03d17852f9e1c790d497cb07cc7994be381ea3e02377c0630ddd1b7e07286de97c30c541ce4bdd826243b25ebc1ed1fc92f365d88bcd01652f3e029824a979b006400d829b01be11525e2c5a30cc52efe0d58534977706ac299862507452ec606580cd053600bc22a4745893a0b9c07047398e721d125d6c22b0b1d1ce680087388f0b0454197477383561a4239cc08b01121ce42ed87718ee240543b947398e721e1c3c28ba18116022480a4739a0621ce42ef8ba097530c6c1b04ba5823a42ca39ccfff0e712e8e325874897433ffc3b84745a0021d123a6c5090c8d1d2626b861d0c8d1d163a285db0e9a3ffc3a44b9f82de45425c3c315073d2d560b18fb3032d02d607a80b4964b0a7c36546d9892e3b2a331c6d90cc509661098258962f101c841475f8ebe427c6ae4ad7a24e30da51fd1271792449c0b88be88e5318d421847158a8e3d62388c5e90bce28fa156c3a3055a3a2a2fcc0350bf11c3603480f11cf51c2e0c291068dfb083c16a82528d2b03c47f44693809604140be81448d2312dc29946618b0e00c22fdc5af220512b610d84ac8bf3039483a80768b57)) (q (ReplayFast.packedGroup 6 0x73284ed09d212d39e60d58e7903563a6429a844d095546fe0d58dfb9bf614d28dec1ab202614dc6149170a377189430e864b23620df432351b9889e45ea8dbc12f0152073a8d8c1ab236146d60d58537202611346148556a36706ac18a91b1997a40fc8b08535235f11c40e651ad871a0f5a8d5cd85081645ea8d4c22b234f0ca4306858ea34b04fc82451a38aea17528cac315035646528d0c01900560522855c02f098126360d590aa9277263446c8e471275467e202913ea33b04748615199a12e0e8c0159198a3370fcc21a5199805e130410f51959d1644de1c38e82a2370c541c191989f13072c0e6845f80a205221e7c4fb09fa2002051c45f014606ac18a8e8b1d063e246858643170e0f3c32f480389ee13e44014f8981460c540d586bd87461af429a8bcd03990ff61fe83389ccb04440b044a981ba12a217ac385208d028e2e580a3062a3b0c2e5913705ea172c54b8abd05ea172c051831514a645a455f42f585ea172c732911b14e139962e58e65155229147c48a629ccb172c8ca85cb1cca028a8ccce8b066d399629f8e650a023e244ed8561040a448c4098bdd132d39967328a16a2bf27742f3915ea32f179c602503f874640fc1cf510ba12e006488549b7a24626da8aec2db0739117e2e5845e8d7b30a435e90e888bf0bd4051845f0a7645748c784f50abd463e5458e311519457655e8e31157d398e1e18e9e9c27125422a445f8356384c29a40a38146117a625c11d1015117e17a918f08be465c8ae84b3039604542648c4b0a02285c7318a46a32f0664362919594a228ac8c9c4011d21117e5298a35157a100422f518f94e229ec88dca8b2236293a8c4c4b30a51419e315857f20cd10562ed801b015210546c5515da2ba2aa2885c14903953fd649f896d0a02255a77ac34d23112ae62d191128147028c55c81ab1cf316f4614c0cf22c12ae62ed8ef5177d246e001870481470bd40518511082a103489b8ab9231e39e47fa891b1cf21654315862706460e2c0a4401d811e00748c34c25985230927fac415081a442c7fa8cbd212e46040d3906300d206540a44ff5864605247408ff507a60a140ca806b20c6461a7fac3b907760e5c7d98ff5232301a40ca518f98f6028a8c4c06d095a35ee8bd839c98f711d40e84c418042088c14c80e082a3309427a81511041309663d8a7a957344dc17a80a30a2210341fd8e1120aa068c0d384ad22e618d43948ab9184a04546bd4c259c22069c1db8373231e0f4c1428196957310942888ab909ea30946204d7b9c22068c0d39055095a45cc31a8d7b099a10942888c25151535ee70881a3034e415425691730c6a2ae6212854f0a2229ec55c8d7aa2cb023c06780d10786461a89bc65f1a1532f60478027212d31ee27b8a3481470bd463d80a3185313d427d8a22814744dc051802d1a16197c2ed85810b3a006c13e826904fe0bd40a48c7b0a2200b48c7816103962b5c0cc9164814731ec89b8d0b0cbe176c17a8d8b011a02a40519107197a462482a918122f600ac1ce814902c20f3c8c884f5185146462ed8d8b011a02a40519189230232f48bd83a30332342c32f839d079e0bd489b9055005605840a4910718f6144456b91659e3220aa63dd1371a16197c17a85db0c564594016801b0b0205242ce85c704fa09a413c827f18f6463c31b86272322072a55cc54f157146461cb83d2a31f38441db81a302be0d7a63dc02d005e144431290970346057c8c78c7b14f5463e56b8834a2cb176c6c5808d0152028c8c491652301462606c84aaa2cb160c11a859c997b32f406b8299230144de685865f05ea14442ed91370b02167413e827904fe0f4c0cb8195076e0eec7d951379a16197c17a85110bb6362c04680a90146459425580d901be03748c0917b197a00ac2c1839d074605942ce83cf038e09fc0c9510ba216246e2e3863685eb44dc17a47d98fb2246c8c4918d896a3a5a8c5c5790bca17528c4c53d12bd435686a84d685eb45ac17a5171892a155a6b5c4fb09fa1f3217ac5cb231204fc8b882f51ad5462626f851722e2137431086251d5a462417a8599067a35ae4be8963129211146b551898c56193c2ce865f03a2014c8b280b320c6032c078818d197a46228b8cd0b0cbe462c8c691710bb6188431284b9202e3a2c0e38d8aa31b145c26f518b8bb604cc26e81cb0c42405c13f916520c609f40c65189879e0e728b2c37522c9461e1cf83a1012245ea8c2c08f01220e828c1c4fd105546068bd803122ff069c84b445f88be2a5a8becf1911f545ee1908323006145e656882f31219362e6c5847aa2ef11ec07a84aaa2eb0b6c14d4ed982463b6410451718a2e135a17ac2f522d712dc85a8773035614dc24a91610aad455e1f48454a2371114293510b8c560c842c1862688bf294c222845ea0bb11145fd42f5a26e0bd273dc4fb0ac12a8e2a0914e8ef315e42f7905d0ca90bd63bc82f51546456c88d4aa3954e2aac2a08f9f0b8a2a8a3bcc77905e938c62f386528ef314fc3bc85250332157c27984d70c4a39ea658ce311c4611746584e53826607426b4cd690a491de6257860f22ad181e31a8e5285eb442c8b58a950bce0bd454b917522e227aa17aca950bce23cc3bc8a9722ea27ac7ba89a7061a3ffc26f84dd0a1a12bc411861121a2054c2be83470692194c30383b30a92) (ReplayFast.packedGroup 6 0x6ac2a086c512c623ec115854f11e60aac0518a8f170e0de46dc8f17074e0e741da82150c3a092c02d84dc970f080c2a089f51056460c75a4a8f83561e144b148f38d8a23cc155820322d64332479c2ab040645ac4b146c585560ff609f83fc8a4f0e1411f82331cba145c26c4521846608fc01842ab8406028c1558ab315022b1c290862506161b1454f84b30a4e3cd48e546c5958e404c29d85f39c622b22290c2ab0406028c5598ac70be60d2654f85270a42472a155c2030692240c155896d045642a455e434984063b241a4890d239e23ea1a4cec904060d2415586c506160c6c5578a8f0ffb12cc8e246c584060d2476487fd15521b140cc8ea48ffb080c1a482ab1d923a940cc86c51c92258a35ec625237917ce0d58ea48557080c1558abf04062af448185438bce23d2155c34905560c548aa837f06710aae1a482ab0a860c5410186bd0ffa1b140cc85f28ffb2f744158503040a379235ec20313ea1af40cc86c48d7b0c542f9ce8b0a8b0db47414543835644ec5c342ab84061af41558ccf11f50aae10183490d7a0aac4e491cf13610aae18a82ab141e0eac47942ab8d7a06cc6868b8717c206641458d9d07563fe432b87fd0d8a022c2a28543044a1dec60282ab054e420c58b85f31add367636289f49adf03a40208efe9a1b1af41d38fe50ffb0c5419e811502621ff41e58657040a14fc41547fd8ffa42e44fa46bd862a32f40d58b87074640fc1d3828b22c214d42218ff911e50d261018a7b11e21af468689571c8e26941a48e109a1b080c53d8d0d14e214fc8c74d0d862a1af40d58e8b1d111af61018a7b0d7a255c4788e4915151af654585750d7a35bc53846bd862a06ac5c383a70d792abe87d897c951f43344b149b78da619d2480c28b234523d68548605053e468a479ca0f0796081417a8842917f08fc19e46bd93d20f2c10282f510410d260cc81ab0691148e6f68a5086933c645384227880e101450a4203844e080c05185230d7a29cc5f38349151e3dd44d9882d0a9e47640a9854722410d261a485228d7b148c35e834991e60d2235ec2270406028c2918f7513662abc54784b3117e089c10180a3151e148c32d83830d7923ce10180a3044e2ac455785e7035646d43128ed5073d22fe4b2830d21a2172455645238406028c1138ab1155e148c7a290ec8a47089c10180a3136627dc5589197155d089e10182270a4625a447f822b209e172455a4523844e080c291865b0706446c0d58a930d7b0f5c2e7c3a71b3115860cc84b50a8e1492291c203044e27ec18a91951526148c09f83390a8e0dc44db4523844e080c8ca89fb04062a4c2e78d0c876b0c6c84d8ba88767470c76843498cb618a405185e10c9d089e101822707663dd4291856103660f142ba84b50a8e366430883490ca61494188830d0be60ed22b0c57512b223cc4d3822b061a184446084b114cd148e11383b30cb6080c1c1852307ad0ece1018561044e0ecc8768523874e148a2f8c02b22fd148e6cc88be8767148c2f883b322de1af245fd04115291af64ac8e47134d158618a91a5044e080c29185cf0ac217c645f91971201173e18a8eb10c5218cc87683710782466419b81a72399158610182270a46173c5f0828b2346179c2b045cf874e42042b0c9b91a062a52291c9eb22de27f21d9c9b91c8e25aa1d8c0a903a10d26718896a865b06ac22791b722f5089e0d582030c52028c113865b0c9e46f42f086210c4a3a6465e839f0746425c1dd83b9051612b401080e1089a2efc24e84991b3a0cb2113c1ab040646f435e86210c4a32f41cf83a3212e3a2c14584ad05ca3a641138e63188211345df849d093241dc196cd2b2345089e0d591bd0c4a0e8c1458cbd22c237ea101ce7901460cb4885820323c22a6a101c0a31cf23dd419691d52216148c32d86291d2e2f9c32785410cae173c39c88f5135220947cf8653061a0ec41d984fd02a617c42b083290692080c1134e978a823a5c2e7c5270ca614862e785209d2f196c5348ba50cae20941d38d2c8a47150432d895b231a0e3c89c83d6865b39e42918ec906592306186805f095e3faa196cf7523ba2f9c8f191df0a7e12d478c8e5920ea0664290828b0c1a0cb43e18e971181478e2ba8d6f1eea150471888f91c8e26ba8eed1dd1eea477c8f0cf17074e196c78c90750332024474f82db07b1477e4d68e4711ed47762ba8d6f0aea3dd42a08e3114de1f644d74ec983563b248de47d9861a3d5a291ce7923aa442c2a08f750cb6195c1d386530a46257c69687d88a4715d42f38961096a148429151db8332072a8c6c917231a1f52885ce7923aa196c31481ab237a193c31284b7097e0e7c1d19097074e0064885838f07b60734847847123b5442e0d5910aa3b73d045df51d9a0c6058401591d78646425a5f3cbe70c3a471a8eace790cb60e0c8e9d13b07ad473e2ba8d6f8a4e148678b8f190a420e9c6b74463888a118a8e6c15f04d20d9283acf1920ea3c5a8e5c53f0ca5470e72b85d1228d39e68e181991cf247348e78f190a82448c8e589aea3a30fec2c851cf9e3215048918f170ca60e9c2f390ed135947368e685411e3238c44f851cd9e3227ca8e5d13921d947262f391a2865b08ac19651c78266143426c51c58aea18428e1d0a31e2e0e9c7918e9e9cf339e435ec1ab237a189435e51c18166)))) (q (q (q (ReplayFast.packedGroup 6 0x1af646080d7014614246dc8d810d7936e6051879301ae142c2848db90e8e18d42e64db98146035c2848969155e035c05185090f260e7c0d589691b7239368668e07944e45bc4874a279c9a0c348b789ca9183035c051850912d218b408a88c106160c6c51385e10c9e23cc1958db9925a247c6818962944f25a405180d70a12142c460831b23b20e4c18581150f26289c0d585670656332648f87dd1992258a513c0a30a12142c18d8393027a0c8412583a11d3212b414d808305b60a22460c0d709a21e4c051850912d20e7c0d588c114d91e4e06b80a30a121e4c312831b072e36046fd8db90d7a289c0e74db98f260c6c6fd839701ae04f46dc91c09bf7032c06483c29b731e4c06b80a3072e18b40e68dab8ada0cb265fc8c519921f1a623c625216a46e429b479381ae028c28489690f2615a43b98a6d01461dcc284879b14c642a2460c79b14c62302552ccbd1549298e11586c511f5289e11084dc8f3725fc2a188b68f2732f406b80a30a1218b432785e1144e0f041df82ab0e7f1e6c3c985430e7d289e06b80a30c5a193c2f08a271b0a14244b4850b0726118c0d183c301960b7c174808314c62abe557890c94c742a41128288944f035c316864f0bc2134419681d0930f0154110841d01963dea35ec62521821af24b4c0d707fb0c541fe451d8a8e1472499c65d11170edc44549238356232429148f782a634da2f2c521066d147625a8e9488c70cb40e64349880e25a206bc3490bca0c6c18a86190616035c2f0864f11e6147423190cd096644fc20391c514c5118e4a4897d116e118c4b148f38146197418d862511ed14765458a8d14e215d430885e71da21474718432d88ee193a06bc3150c320c2c31280a301ae1974327832d124630a4499890d045612c44798405148924ce2ba8dc5144d248e1858e4d11e10cb64ab897d0aea3d5a06bc31b062a0c2c49180d7065a15d455489c91a06283a196cdc52199035e18d83150646189405181ab202614dc2a680931cc6035c1968f88924724b447fc97d12fe465c48f48f78356404c29b854d0126398c06590e88bcb179447b47fd92aa248c72d88b48bcb179418d831512a60c6c18a84b111fd1796051831b062a0c2c2f28dab0ffa15d449989870fb222f24c3c22b188e08ac7948986975b24f472d8920926743c449945e5862a0c2c6dc8575175a23bc2e488d111d6179465f4bad8aea37142ba8bad129536e60518dab82ae35be3128c29835646bc29b493b921e08ac4bf48ff898e101449d4523a12e073400c902c86930d2447b8c2911fe1b1429148ff985235bc25888fe9adf06ac1d1828b1852468c2f38e0714c930a661486c514e130a654581ab07460a2c8d18a8f8bce2a3247bc0a30bc2055a1a4c34911ed27760d18c2891ef277446488f714db1b145544a2791f6150c55549dd91ee283c3628aa922f224340d583a3051643fc0e648f791ee257e36283b59556179c32a83a7076923de05181ab073e0e8c14582e5151e15348df44cb8cb241341d9c49f0ab10d2636283b31192132c3188349144e2a9c55088d3885215cc6d543498692234c8788a2891a7150c469434986922392265cf75014623dc265882714da27745d2895e93bb19641c18ec5066d2686066855891ef196428790388997132c47288d3a1e2234a265c5750692150c4d784b10996017c4b044cb87060ce408a88f709950d26537834911f3172453548c983560e7c1dc83bb151d0ece4d083b321da0e9c1df83c1151e232447c84b1098e101451348f993ba410447c49dda10212c426388f7880a28a21d9c0a302ae46c446483b311ee26b455383ab21010ece0518157236223244d089dd0766391c60285e711f10ece45e89af0456179c1d949dd93ba22f44d783491ad317244d549dd919212c426481152092465c4b048c993e627c42a188c89343028c0ab89a121da0e9c1df83c1151e29bc472908113b92a3e65e80a30356425c74c802101c211342a58bbe934346c4537915f14d925a62028a1691ff2a2c6f48a6291e7131c8418a8a876b24041ce43498bca23d2155c4a1093e0382101c6252355028e1da80a30556080c55942ab876a080c0518ac701460ed410182ab0c4a46f41a442ab876a080c05182ab22d62a7c29f8d688d7b46ac26e43b5876a0c2c18a86bd11e625a472688fe91e7080c35e83b5062a25b431282ab12060c2c6b746bd951e1af4101890d05560ed431288f292a7254c4d08e4711d9367685784d89adf15d487546bd84062a3c2ba83b5063635bc46286bd1b9623ea6b7ca8f055615d41da830b0c4a43aa547c3b5062a18941018a8f237a258a362c5471ad119862c286608a4f3fc426f43b584061b14155916b152e149c765852704061b1415589030456151c6b78d9d06f244e41da4d9d8a8e44e43a3c5f1073a0e7c25681a30e8d35be30e88c09ad312d4686cd99074e35a2667d09f00612e1e0d5839e8f03102c26e45278d8a080c4b686c504060aac09f833d06721e0465e8526954b41a484f918091e708ac460c32f0652045430691d109b91b16460851b0556080c36288f30a7e173c0cc917d0a4a08ac257860b2125173e2e7839e951f080c479d1cf12f9230647982ab04061b142f8916b11f62aa44b1822b0a823a940d188c11362415425691730c6a3e7c55248c18aea2302479c2031d4a) (ReplayFast.packedGroup 6 0x3fc607b85670f853fae18d83649fcb01ac8c84fbb9a72449461c4fb7871606527bdcdd11ef313a46eb4f758c46186c1b24f719816168c6194f578c5a189c268833c9e6b0bbc1ea4eff8bba01d42ce4d2d8cb634b206ac03d01a93bd60568fe69933177c64c4ecb8bb6405a386c1f30e192ffe0748bfe9d9319648264beb81ce2faa75dc6330cb20df473146b381ca1aca128c06504a13ad632e90348d771aec3388077000a0952758d13107993a3602c8e8d02893a963168e978a2a2de274ac04b010539e617786089cc7143c323441b80b2106a18cc3190671393614a83a09c93142c26c44c982361322703c50b0add37c602a8059039137be046809308f537ae240851f228100760478091019e03447dd801c9b7303c40594db18b0608d412e831d044536be34e866c9b0b033c2ab45bf8b7e189a6b7c10b039d34560e881cd020e41f2664c059029132f601881a7230d329e1899068994b449c5f4912b1771326e20784b909b931ee0478091074504be097805c94db024c5364c4783e60e7a1d9c3b31bd6329c1518db087670ecc14f82a519490ece64d82a11b5d06a60d483b29853155c29a44a9819212a260ccdb7195e0a947004bad83d2057a557c31506712a960f4810d02b929b61f4803094cf299c6728bbd02de334a533ca6317a205d468a4a6382d205ac5f9428f8ba20a3a4d0c3651fb60d824c3c5470a822a5a4c1cdef183210e46f84969819226820d0c1a10395254e25f81a912a6257e709853692a714c4299845503523a02491c4b5096229c2480c1a50a6523ce0d381ca91db18d43fe862691b30d94088862691930c5c18c80308ffb0c743fe48c180aa3de2445c8dd12061404478481d83e206523fec31f00611f0e24784a48be315042f8479b896a151c75d47939cba00c409584d88bf330dc2fc8cae8e8f386c70083c71b2117c62a38a668a8715042a38822879f13d41e744cb8212042c3134463820e07321fec0a103990ece25f8532865b0ee47db402381ae13cc01180a30cba15bc4ee849f0ab206ac49181cd0c320cb2011c02307fa0c6c23183b314d9118e06b802307fa0c6c4af84f319910ff618d80a303563a641d19097073e127c0108f708767035c2798cc900450bd61fe879280470bd40118aaf07662334487919711890ece557879b1c8e150c4e5420388d2193a011c0d70146055c1d984cb0046236427f87c308e642da011c4f30be2008c3128d8509ae102c8b282028047028c0ab80230cb218a423181a30ade156406f83c30b920e74484890089970ecc06b82f5099623b427b88d8899715d405186590e8e1ff440e904d13ba132a3fec8b51176372c47247478146055c6b791b08767035c27987fd0146055c01186590c52118c0d183b2804712dc73c87470a4e008c26b47fd814619640ab82f501ae13cc3fe888b07fa41344ee84cb237630a2445c7fd1c9213dc5d647fd92a639243fe47858c4a135a1fec4f909ee201a17ac0d707fa0c54279878505ea1d423c2c0a3093e18bc0ab86592366118c2b781a30ab11d463c284f90ea1207627c84f70f751e4e40e84ff143d1e1641084ff14451d4627b880a876b400c5f040d78146035c31683b50cba193c3a885e10146197444580a30f26142c2848d810f0a1d1c72688c08f0b028c3c9850b0a1223243c288c19552272428e88428f0b14243c285091c0d1e1672488fa8ea3028c06b862d076a197432789690bc2028c3c985090ea225f44bf831b0f091e4e051862d0cba193c2b7847313ba135c25b83b28ea3028c284850b0ea21f7448f87930e8e14744b1479392fe25f43c2c8c922de258a3a3c6251b0a06ac623473f9306054c3fc46bda0c6072a2f8c0030e61149e0d58536876b0ed418d898701ae17c439f8a6d01ae0ed418d85f10e7e261c4b486bd1182298c2938969130e17c41da831b01ae1cfc4608a630f091cfe05184b70356425c01787928be3261c4b486bd01ae17c4486897d04560cbc19481150c1a474426f45f181ae1af463d83b50636261c2f886bd0e7e23cc0e581d10346441c0af8ad7108a150c3e3473f81ae0ed418d8cbd130e1af447984d909be072c30e86210972104c3a38ef50e7e0e64731918091e7028c06b8969130e0ed418d88f30f361af4316813d1b72068c0e383b31d2a1cfc55285cc9d2b12e42698d8a8767192c1d9856e9b730e8c0e6828b012a36e2731c27d044536e621091a30bce243a479c0a303561dcc1cf909707463a644ee854b004241ca460c97f12c645a44a443b581ae18b44b486bd130e0ed42f0864f155e36e4312830b11e6136485788c09b73035c4b486bd130e0ed45578e791182298c3c284df03a2289e07a8220876b028c6dc8e79076a27741d943b5955e028c6dc8e79076a398c2f8849f0f36289c8318e971d2a10b400d84b90816442426c4e978266064274acd371c6613a47144a27873e40fc0e581ef0266289a73cc1ab0ee6277481f4e63872631ee0998c7b09bd36e631284d71b0a102c6c0916522f533260518cbf8cb243d24c3c0a301ae19640ab86bd0bc218b4231856f0356068c1d948c192c6151c4b18f5912911e4e3b9903d0a6d1af606b80a30a1625a4316879311821af42f0864f0ad2074465f831b0e8e0e7430e898709b932fe05181cb034e142c0d1815f0ee614241c98aaf19924334513ca27197d)) (q (ReplayFast.packedGroup 6 0xb2c1a64281a39e02ea05ec5b90b7d02ee162801f004a1aec63082d718ea02ec7f180e08177318416b8c75092e31bc24d8c6d07ca1274639801f059e318c1648c6505aa31a405e80bb01f600b400b802522f60e6462d8bf70d3e0ab462f820f002200e41405077863a41dc84f4f0d85c23c328ecc0eb02f601e2147c2d3051d3e8673e8c6c8d93006c041428185022e6a0acc48502b231b235dd1e3236e318403281d30d7631a40f581f323d2317462d8c7301d6021c3648c6d02b2319c1418f9918ca31ac164803b1dd50566244848102b11b2635d8c6903e631cc0f784e918b11aee8e086c918ba03ac0e980dd01920f1c35d8fa104151aee36491eb18b2317407581e918b6021c0f88c73236e318416a806503a61a9c35686810d7612142cf91e718d91b268f58c5918ba03ac0f48c5b010e07c463991b718c20b5403281d301ba059c8ee91e118ce19148ec8c6d090a1a04364828318ca1ba630186e8a3d747ac8f7c16f18b947ae8db8c6106860b5462e80eb1a363f3c8f551ed84f2317a8f5cc5f04f231928f4c1ef18ba05bc62c4b9f973e31728f3c481206e31ba8f2c0ed23c50d361a68c68a3c7332c5cd51e198e205ec62e51dda3ba31728efc27118c147760b78c5903de31a40f8865118e547667c9842d0a2a47561f884dc82b7121c241815aa3a309bc5cd51c381da470a8e7c2cd238509ae1358c66a39b07bc0b251cb8072099a8e1c26d18c909be1378c66a38331948dfc28318cd0a7e163829f0519099e633826718bd09ee13d8c5e9db707641658680817302e42d6c18718cd10ae248842a82b731b473e8c6e82b331bc63a85af206d02e60ac815b017203dc0c740b982b601ac0b3834118e22bcc2d68b9b032e0d4c1aa834b18c202e463680c187e6399a05cc0b9018211f421d847f090e31bc63a809301c20b9c631821304a63b6c03e51bd98ce0d4c630506b87da41aa140c28118cd3f5e1a98c66869b0d346334d558112355268cc1d303b61b6e7eb8c728857159c2ab400184ae3bc477380011a31003e2d184870db61ae4215800f00111b5e14f86d6a3772e6c13dc27b18cd46e663091b784e2319a8dac1ef2367058c8a5cc670307060c0c38b9b087631c2687cc5d03aa418c62d4cd7801231b2665c28718cd16b60c18c66856b0ad446045a98b5a16a21ffc3ff19ad22d66c88be902e6343a423c17302f205ec66547b793d221e4090892c8f431e843db8849023a211a3dbc119023622d23d0c7bd0f4204843db4c31a29630c28d8c11d128946be028814aa2c301640a54fd183ba1a843568fd10339430602a916098530e8c0f5839c90b71ebc446811d10b515562aa8c2901c142f607b8e949fc3148419d4fb9803200bc20f4d578af242ea66ec13f2181063e0cb8fe1031d336e2ed8cdc8ebf1d7c66d4cdd882237ba614c0d3019e024c0478c2899ab089415d4c89a17a33520dccc891aae06e466e4cd98122023c7dc4c83990633628d5c093011e187429b51a5836e08226c2c0d31b094096048808f204901d620880751d954666099901e889b11342a58530992f177420b8c96a32b0b0407980b0a323160c11b8eca86230c4408b832a9e3718ac30a86130c52173413685c28dbf3c6c36f47a38f921f8409087a2a31f18ac31482610b9946363068328a30711ac07a848b094d460613683d4a2ff0a141ed517d85ae0b245b85179841e45ce1648254a2d711d420c516988ea3fca8b2c6491feb07cc2b74df5831e0a1c0c8488b8c5e18a43168ff50c56222c1158df515014586315862d1eb525e6448811d10bd20fe41f811d12f1457e1c68ffca2af2eb41b448d986c20d940f788d902bd455614b83a29f2300647c8513981da3caa898c41109ad311e0f68c46a25b018407682c701853c261e382cb1e1100860178027004200646bd512b8a16137a76cc0fd03ae3b626dcc0491b714496029902c9ab3016426b4c818bce17522bbc49d1e610ffe8928d591901001e152800f000e1adc33b866717fe08c42bb83ff0b19449e083810b0a6544960dd8c8099c70b5412b4bc5890e2f12307c48d086513be1a3860f09dd336666c8c6c99b731c466d81b719c9336667181b719b1320664781b5190135660dc8d58a2431e243a0822b0ea5446e01c8078985744b40bd816f1a6d2f1e5e3817b02de34ba5e3cbc702e230aa885c62d1cdd44260158142a1ff00d404c47098996050a106c709041943ee2b381f109b212ec0af50b988ce42e2876c51b036143ae32e83d8a1bb1c2410550d1806a01e2866c0c901ba129a85cc48b22ad42be00b90aea16b07c40b146c184220a7c36050af805a1072368c48f094d19fe368867e975b04345d64e8780963a1a7b4c04b02913d0e0b1816101921b7600b808280171b74215800b001e3b3a2f6c5ed1ed12f861968be11e860f52854c05b0495426e4648031024a0ce2849c11b0999329e3178ca69147228c820489f9cba135a439c89f10e53cd62f4909b1915228e1d38f34913f228c45285c9113e17a486d9092a1370e9c86e5093914a17241c6865b113e0f541d38c8b11450dae1b58eb8a0eb0dac7e6504d8a3e357a74fc39f0c320e84048864f0bbe3a7a824c1c7036140f601b80ff036a03ac0ce8daf00f1300e07f81d5033915762ae81db180540d608686f6a02f122c23580b100361152346c0370d19) (ReplayFast.packedGroup 6 0x67c8f28663087631c468c8c5c833f46dc630818323820b246658b9b23ca002435d815902ca057c1a081670001060e2d1815c82b305640aec06318e905666658b9b238246dc6308c590592479435d8bc5087613a436d8c708223119c25340fb82ce0572061c2cd0d0902ee1cc83d280c746fc6328c6700c609c4630827d01ee2e6c62f80cb18ba1244793820f0592479400486bb04aa3b9c3358f2b02ce05bc0af8c5880c7319c8ef91bf18ca319c62e91e50bc60194164828704fa2e6c62f820f017631c40bd8f2b0cd619cc35f8ee70d9a0954374859f18d23ea414f8c7318c6018c36c8c6e81770b2462e84910956159c63981590176316468d8eed18d202f6044808718c60e6462d40bb80121aec0c3815e80fb0f9c2fd406383b64262007c3c70415002e07c8f0c80131aec012801f005a002c62c811118da002462d800f08fa121c242847f18ea31cc637852d08a616ac62e82ab05d60b841768c6118ca31a46658d1b1735003e0f08c6101f631cc0888c6d0016316435d84e518e2003c8f2819f18ca037c2b3818305c20b6c2a88c7518c6168c12c915304cd003e0058c59001e0784630811118da02f4634806305be0b941768c6518c631d404482131571018e137800b18b2030c0a980bd18d20444636806301761a14337807d03c231840048c5b017635541cc8c6280fb10a403e91e2818703ec639825704ea31d4061849d1e4e09ea05ec11118da002c62c81e118c2018c05d834304ea31d406186850cde1ae413d84290dfa02f48dd8c5e84f702ec0f08ef118c109d612b81e118c2044463680bb0b463bc4137c0fb18e6002462d801f004a1aec0458c6f092a14b44b480e084af03ec639800918b61aec06f8257011631bc296855884af0784630800b18b2018c05d86850d72095c63a82e71d9a318a12bc11118da02ec2d1825683c303ec63981e105c6318c1758c75011202ec16e8c6523ca002c62c806305d231a40f1868b0dce099c06f86bb0ab1099e0048c5b022231b428d852d089631ba0f0c0fb18e6067c0048c5b022231b40058c5900c602ec016801f004a1aec2478c5d01c2075c07b8b9b02de139463885670aa2146c2968c6f01160f943418edf0dc200ec01c844718d6317c22d8c16833f007c01286bb01c63d4a061c00918b600b404580c318dd03ee0058c59022213a463640c3892e06bc22c4009804a007c07d800918ea066401680171e5e030a07dc00918ea002c62c811118da127413340c3a2f60e8a004d1b718c2002c62c81dd022231b405d85a3090e00240618c6523ca09ec1a181e118d1030e00480df022231b48db8c61001631640ee80fb0d760b6c16f8c6318d20d0c27484e50de231cc63886b70d3a1bcc0cf400984de04446368487236e31840058c5903ba021c03180bb0d123b4c13d827518ca030c0048b9b000a054c7754275801631648db8c6118ce0444636848703ba02ec04380630d123b4c2d18275221a317a13dc11118da121c0058c5903ba02ec04391b718c2168c778426f822231b40058c59003e009435d80e301c2123c133c4e918e5078616f82e518ca318c8f28d5483bf31a48398c628307002c62c801f004a1aec7aa80f918d23cfc1a18c60822312347d740bd80f60014129400f83ae3172005c02d001e31d408882ad0016003c63a82e118ca0bac6308065021a316c1768c6905ce318c10991e5017a021c05d80fb18ce0a1c5cd81df02ce060c03e8c5d0cd619c433983c70d7e1a6c34086ad0d9a0bf41058293033e11fc5fd41df8016003c63a82eb18c2077c1738c631d9a0d0435d816283bf002c0078c7505d63184032810d18b60b8463291e5017a037c04380bb01f600b435b86b90d3a0d3434241118016003c63a82eb18c20b9c631821305c231948f282ed18d2037c0868c5b0222043c05d8af30b3e16dc63681df0d460952007c00b001e319416d82dd18c631840f086b704ce167c389426783c21adc005800f18ca0b7463082db18c6084c66b800b01be00b421a41e1821a316c005800f18ca0b6c63182dd18c2084c05e80df017603ec0168f050d3a0a4c0cf85d1059d003e0078c6100160ba463482e318c607841e38c5c83c347943608266818747942d1914304f5003e01681e123ca02f4032810d18b6021c05d86850016037c01686bb085a31b42d1800f1de20d048d940bd821a0a0462d400b8222043c0168af30186002c2178c6c8017126c63a8025003e1aec06180e101c609bc63480bd18c2043462d80bb0b46121c005449b818609bc6348111021e2bcc2d48f8a80170a040438ef100160d048da426b869e319a061c0c319962e6c07691c0818709bc63480c318ce0d3c68740c38916043462d8087017611f405e8c6100ca030c35080fb18de2fdc13541df83be02ec07d802d1aaa0d360cf847f059f146c22c8c6e855b440c636426f821a0e9c087839e83c3121c7338c6c817b3f5c088810f00562bcc13280bd18da16ec2e08626817b0444087802b04ca043462d80bb059e09bc5cd91c3017a0784135c48f18e502f657980bd04de2e6c63a848700ce021c13582ac859f4744012801f0d7603840718af30222043c0158265017a31d42438067021a316c04380bb04d60a04156d1cb1dd50a060ea8c5c84d71aec0b3816281770b141408c75005602ec13585b104c909ae05d826b18ca))) (q (q (ReplayFast.packedGroup 6 0x3baa509ca131496101452a4eb38192037425547b3853e1ecc09087da9d0f45ec81f4e0b806e03ac0ba8076858f022416386849c0f03e42554df7946a13f44054ddd86da3ae26bbc625097212ec290900a9aab13842718d3e9a3302b42ef8d8a9a1f08f41094d018d76170a679d1310c423b2a66ac37b10c92ece04a8cd482e305c45d94cef804a050a672c1fd108e2eda0a5c02d0036052a02dc05b1ebd0a4e149881502421f424bccce512f2046c08c895699cb20843da81210fb9228616a82d11b8d1ec63d889fb114207f44184ce390661fec10087b299af043c8e644eb896a151c2754cd3824e04dc0184c5b83aa316a667c4f71e051ba60ea86e88cc700ec331442b83e610aa665c089225931d607a901692a700ac4a940238b16008a06bc58b01ad31ce23f914097ef18545fb4c7181f208ba637c65d1c0d24be32d892e98db19742b74c6b83123a52634c0f900dd319e0be8e8698cb03948684c03836a300a00ec0290039318e07a916898830c846204a638a163ad24a9c01712a505b60b68a62803b005400e4c61863a427a62fc3e723a928962a08a2498bb015c7594c5b81ce469262cc143028e016481d4c17854243fa088c48b02212fee0f5907287a30f4432742e785ce400a1b7c2d706dd2fde30d86230895217632d885c8f631ec40ff820510e91ec63d887f8978b0bc42f58604977b397c0514baf9cea2e7e24780c90aad098e13182229737142426c4af382be3aec0b24ad7a1ee3ecc26c4acd8cba414c135497d86c635b41cf497b82ce22ca4bac97d0b9225d48b1897a957319443014a3fa07642e48064a199cf20f6a497c6312071235e3159134899312c426448d58bbe40122d2c5730b4923462ee83031bb9231e6fb8cb30542380a45cc817159e17bc56848178bce17a456646659b2a34ec0b78c3a8623021403080e5229908be24884aa800f083c03282a5007e021435b80070cee199c3328f61062208ba1b7c4870b463be209ac36f213604d475c48038cba42921e7c3cf1006286427f88169167135435e47bb8f7622e489b8fff11651eee89b87bb118e3adc1bb865b11a214248e988d491a322cc08a88d11d6e13cc60f47bba26e235c49788d111662e943dd49698356425a497c8d70f7618cc49788d50cb21424879492f840a150486448d791b63aec46a85c9222e235a480cd7d1a3e05bc605426585120ba413248b583d60f0a1b8c3711f9921be1c38d3690bb0e0c42dc3370c3e191a389c3fb21cd19fe02084090cfe026a37ec5ef1e8d089e1138a2108062932379c16f02e22eba378c1d704111bbe0bb8f8c8dd305d481e46db8232047443746d9855a162474d801902851b066808cf319a62ef46728d1b19dd018e24180628d7b01646bf841e8d770fcc21646a3803200ac0a246a1925e101c4984697827604a4330468d80b23eaa345c85b0d16046c09087d68d17206c08c89508cc710f42ae8f0723b117ee07f868c8b83120483f45bf839a01440e545bb80ae014c0e745b980c20b2477545b7870a04e426c8625097212ec7f045ad8626329c6674551820e06c224dc0511c1511be02880b088af0dc475c444b87e610c221ac1ab0e3242440e6442f8a9a24021aac6131ecd0d4e02080e7036e41e40ce434d831242f219dcd771535091609d8244864f104c26e42fda0ea015c1b542eb86260dbc09a833a85c707f41e542dd84721512167c5df058509161229020855b00b400d8142853f0a7c08d811d10b90a7e447811912a90a4e14988890232252a149c11b023a215a140c48b08d6115a13dc541152109d62a08a9484df28fc56b426b8cba0f5a133c65b23023d8a12cc5df094d095e61588b484a318342b884111d960c9c26e41dd86360772109c5dd0b3907861fd84431de9077e35e818c83bb404c2938c4722e1060e325815d88f6056e07a80ae82b3261c32940fb82ce051c65240c3820e412205ec0ef018502e61a186ef0d2e338a037c2e10611018e1f0907a801302340548cbc800b11bc1104001a372319c00082c905063192000c15b2372332c5cd806f18be083c00280e300c602e43358ee704a6002435f91bf18ca0a7c63182550002316405e839904a2077462d40b980de317c6658b9b0072000462c800501c647bc03b406f84fa319a031d1b90002316463481e3000a038c6658b9f173500260008c59199647bc5cd400180121aec0b291bd000231b40c1806318ca0b246658b9b000231b400486bb02ca057c05c800501c6452c331406380121aec0b2806304d631a2031c00500121aec0b2815f02ce0d040718ccb1736018c63082d51f9e47b2031c0090d763f5c0b2400180121aec0af85ad00121aec0b2815f0172059c1a0800501c603346658b9b15e603e462e819718ca0d4c1a7835506963184634919b059207642cf8000800b018c0ac8c6d01f605746378c7502b231b424686bb00de00140f0907318c617448db8c610426470416487130d6e3c14149400582ba31bc045815918da12340ad806f238246dc63082c923ca1aec12b8d55000a077a12bc15918da03ee2cf860e800b056c8e091b718c20b246658b9b23ca018400486bb1d9e3bc4002834106863bac07d8c5883c331a40ec8c5c82bb05647d0415b82b605720cfc5af2115056600486bb033e05640af80b902c9067e8db8c610306332c5cd91c10592) (ReplayFast.packedGroup 6 0x214a06ccd7701b106860b081a102c5350621883f109ad228e31288a299af142c8294125862a04925c3d185170d007e867801e982f039460b4c858cb6457a4a9c02d12a51e060438c8486af0d5c66b437789721e02133c37704cd1ace01a86b28b7303b42dc45ad8c5e16b2081c1031fa10836075820c9883009c62045fb82f217ea697c0ef1db534968c28d7a8dff1bfc61b4d1d84f20d7a18ccf6d06320582226c3151d8618bc2264c778c3a3402613c2831ebd02962ef80a5184d2f466148fc086cf350468e8d2f1a4a2f44165820f17e20d9c12a480d880a100c4064be18922129a45fc62707da134c20d40a981520172346c62f0d1a22fc7d5444d9cde2f8422685e0866b08cc11f833518ed13c632884f080d704b403548c9847e016419f4521a116148419f48a3862e422c19388c88c0b179c4518604a0e741cc741517186fe189425d84b900d5452e12f914a83bf0e2c0ef5169835640fa8a9c1611eda12ec26c4f879f0e0f5a89bc195226e4732092c385024a2aba8a6c3850e62330c0f78fb6a2970a5c11151418606412289bc197020a065289ac1a7006136be28f8dae835b06b429b427b8a8e09ea801c1af23ad2e1e7d48b86916b0c547419003116a3a2a801c3151d06400c1ce46a3862e1a8a1dac0db07760ed2896c521204144660668308846b12ec11a5103876e0f4a87fc2410a8943ce181835ea1ab0c6c3bc509b8bba39ba121cd27213508d6121823500613f8e7f1822ea1a3334c72450c9882e3eba85ecc3719f605d46c850b99d36132a384c8c103a11b6636c8708878342e41b243bf877e0f0407050b986260d3c0af81050671422e0a0908aa157427c26c84d70816334a84fc4b91cba334c20984de9b030c6c6c0839e9ab3356426c509b828e33ea84cc1f301c128a66cc8a289d1304b4744508b825a00c26fcc54b0a6211342288df8a0ff0edc1b98e0ea0f704141b242eb847e0baa744c52120e92f8632e9025062a3a241bf8e8b035a3b045f05079862a3a241bf9073847e3a2c557906d820e0512835c38b0a31414e1c58d26a0930e2c1af5043862a0dfc822503d8716298a76cc1fd21c11db60b48ed880db06ac18a876d00da07cc81f5039a16a34da512c547144935de66e8d769e833d042b75017815a07327eec30321d5349e8518acd959a31b268bcd6d06d116de28585b698ef397426c4c59a24e3162182c0cb1fb90bfe17f830501c1107663b8d170546349a02ac41d00aa0742807d06d1319362609f8aae978f2f1c6c4500b8ffa0d927f7c40b21a93f9e836900c9fcb2eb40e54d018c4218946804fe1a20e07427ebc1eb219a11dc0e647a79c7e1e9a351c6a3067931761838f508007000c62e4e41800639023a2c0030e893bae0018eea9aef000c6bb4cd38006334a743c0031d0d2fee0018bfa826b000c09a4acd80062b322dbc0030b6d198600186608d2f000c34b45ad800616b2004c00300113bce0018ef29f6b000c835400b8006002a476c00311d93ebe001900e8aab000c2aa4f5180063d4244fc003113d35ee0018d7a97c3000c5f04a6d800629b2196c00306591e4e00187929193000c46442ab80060aaa3fec0030ff9148600185209f53000c8bd4fa18006461a7b3c00320e5298e0018a629ec7000c7da4f5580063d52070c00301c100c600180309cbb000c72e4e3f8242046c3e647ff880e1ffa6c0cbad06c535be18a83852089339672f8022997b291c4ea908111b9246e001800b06bd1dbe2ef80ad05811da62228ed08ec700ac85547058c5217322f2c6250a4d0fae1c28e828693288c1a48a3c824b0494035406d848a007a035c0030bc901a614b80ad00d20fac1fa8fe680d3000c65e8031073235ba00fc0031776404c14b8eea8027102c26b4003800601b46c08013070601ac19f911910ba142427981151d7a1d8a009cd8100da0e3400991191b02007c034891a8027000c88c8d810a12007c009870480d701b46c0838d00d51d961d38f4080d701b46c0865b1d8901a6034806b04ad1d5e15b81d08e870f7c2044731870209aa38ece291baa168c71a435f8cba0f6a0cec5411c65007e2878fe48027059c00f801302920d7a06cc13f09b9031e28d819c80db031c6c0864500d9031e00180c70ed217243b740c799ca01b400180d9018e36043b28387050609f43a1904f04561cc438e8f5f094d1c763a18e3f12361d5c0358069003e004c38e4ce58b96360238ec71d028604646728a669c7f01b400183910edd350e71f8d429ebf02b41674ebf822a3af23b6c315170d1d5609f84dd0c4a0ce2036c06d1b010d7e0358069031a329448d406d8eae1d54035806d00060d7c1d380690b9617243b28769209e089475f82888ed715cc202858c8eab1d543ab80030eda30142f3876a9ea718c43234d13978210e46894f3f9c7e3502089c4b702253cbe1c58ec09e5704e4821862509b13a9e1348da699130e047534c5d8c5a132c2698c5c837306e46444c7f880225120dcc1b9037606d463f49598a82151c4ac4f278c920f6a786c4f713d13216042808b19093c1e37080629dfb075c7f74e419cba137271fce3f09d2138c71e4e3f9c7e13947204ef980ce121c77e4d319a620f1c6944eeb897e12f40184ecf8ce61b343654daf980636bc7054ecd9a562aea75ac16b06211d160488744949703b403082cd090e)) (q (ReplayFast.packedGroup 6 0xb8c4ea44518a2a290431d856700d637ec557812d062a18bc22883a31a0a07ac1e189e501be3344806499193aa0eac4c84a41862a0e7431d856708a32abc09690251d0608cc8458315208a01ac3178d05146a2794806845108d22ec42534a3581b622d2518c6590c8d1d5e3ab8842943f17846824a198872363a31dd0250c760c54822463b8c760c54839463b80d618bc18a8e83155e22d41198241047e04b484580db01be39744f2863b0026155c7f3463b9432391422785e1200a18ec32f4a198aae4032506c0f7067d280606f911893f7036c064830893cb06c481f49d1954a3dfc1cf48f7988610e471e48c98a822af2456c8b91c6d21762a7885c9083153c13a8e328eaf45b44224755a1422aaa19fc04d0106012c19f45b18b6a0a22205ca4522da291a1c1c83b080a207a1bfc4d51d190ade3da8505112104c647885050f8d01ae1bf85b100d622b415b87570cb604c41c1840b1082144a205ccdd08161d523abc2b70eae0e0c420cd1d07063a0a3abc06b056e196c09888ad0a26196c1c1813f214a1d54464875710810ade456806b0c5e0dfc47b90a30cba0d7c0988515027e1d540e888c91cde102c15b48f78a22322428b48ad80d60dfc693838187023a0a18cc31904ad21d6421883d21e220822c2c58512191bce63e86f319290e0611c80a2826304c41c0406b86fe01aa42dd10d04aa0b2470a433d8c4a12e4845833c80d701ac2d8c27f1d050ed62d8828880d701ac7414361939641044e4406b9a3a01aa13bc547105501ae741806b076a216a035c277191221d40ff875b04d20d8418c806b101628d46158de480d709dc644887503fe01ac3adc75b1bed228e26b8cdb1cb921d613b8c890a2e0ed61da827690df290452141ff8cb63d4a035c3c500d607fa42ec9871c65216e12085cc90830e0c1ed452180b2107a1c0c3810a420f5a41ac0e501d6323a3fccda9193a0a8c6e3444d8ff2305213bc3c5064a09dc2264803805a006c0a247f99bbe10e46f143c1891a381a1b0c3130c6a0d841de83130c6a0f022c2c8f121e224121f9c5b307e63a0435d452186720d5c0c644c9806e00d4000420b81d6082a20ec41d086e0f7c5ef8c530b82315a20ecc4d18a22f6c1f085c087b7196c1ed4337891e15ba035c277076a0dfc03543338a8e2a7a18bc547155501ae035865d22fe3224821806b0c5e0c5c3078e671f3216cc25c8ca718be0fcc401858506320ccc8b68845121e272c0a9841c862f19748528317099230dc71485e1087211cc71043178cba1fe42b383db07ae09e487183370c4a188c18b8397204a148434883f908d244a2401c65d011a45c426e81411d8202ba3fcc4d5155d102e26a840b1db501ae644806b0eb713ec27f883480d70dfc644851705fa167c644875b1c5201ac61b910704fe09cc1428caf1b6e37543d9ce010f0b083c003917280d710e471084a32196102c8b888a300d613623adce7d0b5e16cc7178e350ba237cc2c2c0910c5e16148b883150c4d1cc62ed9004876b0ed4284875a876b410c2e58383062a3a0c5578e8b076a15440a687f90bc118c62a08e2a8b0b188c2c2858721160ce213bc2770c610dae1b58e208c63410c83c45b7a1a6288213bc5b70e620e9c13b86312082291a318c7311e8a0e0413b8a8d155e12c427b8d7484ef0e041af865d1d76143c42d8277229916de1c085b70c6214446128fe30bce38d2318ca47157e333c54642758a8e09d22dbc65b07021eca226c1ff12e90e2619b833900ae39da17ec8b91aed07fe1c481ff19120bf42268599948a13dc545444d89e632241c0865b1d6e2174853914d089a287c27a8a30889b13dc27d8a7685fb0bf454583811d7e2aba17ec2fd0a1a3caa1b5cc37087238a217ec2fd143e3af408a8eae85fb172c1c0865b0b920f6c177860915962b143b58a8883ff0e240ff8dad09e61d6c17a41ff871216dc1bf879705fa07fc22688030992410c8b885e109b2135c2058e8906d513262cc85970f0a0cda226c8af10861324545436b9086272418c88f683ff22bc4218abd03fe364217ec7970a2a1134318907506d60bf4268812d0b5a200c2cc85cc889b272428a9043108618c4226851d155111363cb9171089918c655e88af0aca210a2dbc5b7115a18c455d856510811fe62348baf20191ece7628e828e7f101437fc4c70c161632318c65b07061cfc42e86470c3e18c419c84251c6a1d6c37f8a428eb70e0c32d86470c3e0ce430e885d09ae04b4852859b204a410c11985210816178237fc057028a00b42188e290b9609fc20f86fe8e7f14242db8a890f663af22dbc3830cb628621c4ca0f0712274439f85b709f627ea2dbc75b09ee16dc4f2473f89fe1fe21c4cd5d0cb21cfc1c4850f0c8e18c45068d768e7f21d46ae85cb0ff22744500873f13ca1014849473f8cb21424830873f22a621ba6aecf0313f52fce6ae8bf280a701d466d84110bb6326c6c580531c8246440ad48eda0d21984476488d8122023416043eb84820faa1d4c88d085221ea0aac3a902aa0d1a7e0ccdb2322427c8984fab8822408a772c52d03da3b9276dc8a30671257e25b895f0d213b2e3bf89539ff61c923d2c95303563e2236dc7a50db61fba761c161194939e603a8ecb1c7f04f40958fae9af739e47af47b39082046c456429f8f660a7c40f4d77884a38d23d3ce3f0f4e) (ReplayFast.packedGroup 6 0x1b21c0c06d21fe17321b3c0c5010509de13485448483128c13b8e83062a411412085e102ae17321a4c4290b490cd68128eea86632a1c2148a22824b0494189838906c90b8e31d834882b7362c028815a85ab03dc14442b784d22682126c24d0ae6169a14dc5e9228d09de1b6806c8473425c2a8814181b60a6c614406d80da04941c3806b028228444e588b91809054614585d4828301ac092838700da22e40a0831502a20e9c13b83ab073a27140f7c28b1e8d0546092806b070e01b46458812828301ac0928387141e01b450585790bce0c5432a83a7073a0a2c640406d8b8e01b209fcaa5207e04ee0f7839e81b310bc070406d824a0e1c03685cc8187135447b406d824a0a1c06182392042030c11c806d0282049409f8c270831030e0368141024a0e141c3806b05061c2409f84190a2a1d447b68023056e20f2036c15104724084092814102a208e41418f5f04e201ac1c3812902760cc406c859f070a18bc81289d100da1a5c8a585150ea20fcc41090cd08160e7c0618703089a0b5443a415182a2049413e9020835b03e47e9915d061105460a08125066201ac1c380d9070a0a0c20589d102a221d40d682b781ae2f1c5648a0505e624120a8c4f301ae24140a88a050756270213bca0f075627220d6c1310a0a2a3472d89e882a32b248408a048283049413e9021024a0e140a881ad00d60e1c13e85151eda134426a812d02820cc431790250b5219847ab85b304ee0b8c50f914b07660fe422182b7074e0e7c1ce86f705160cd41b386511a922f4c21c8d5086cf352c6a9843917a90cd619a845110890cd619a8366856f3db4410839d05160adc69e8bcb087234fa13bc06b024a09f40d68387070a054428a83310c5e050409690250cc23d5c2d98277067b15b472f42b786ce114480a8153139109de268862f04ee34142b384690a6109de26a87b51eda0adc1d3839d05160d9c1c08991067a2ae413b438188a20cd655c833486cf210c1c091a310790cf645881fd14210ade32b83171e22182482082f3141d06b6092827d204201ac0928387070a0544141827d04e20adc19881ad21c627442cf862f064a0b8c866882113ca28fc29d8e710bc20a74440833509fe0d9a19ac45104ef194c2f38a0f224627220d6c06b024a0e1c1c28151050609f41388331056e050487190250cc20cf48a5822305320a2c19a84d3035a291c51e91c9148906b64e888c108ce0aac0d6827709fe227a13bc843108a09dc71843819086179c422433d867a004c84542d585aa25a215bc8f70d460cc408a862f064a274417182b70c76433424d8821207e06643a883811bbe38246248dbf1a8e32ec68d81bf0d650ade17189d111ee200c2cf845b10ea0adc14e8e5f0bbe15ac161805118ea41b43a88e671af22f1c226820f0592095435b86e10cce2fc420e8c48856f0b8c4e8909720da01442c288dd056d16166bc86f3178e0a942c249699af21bcc5e3820f000e095246ec505134a3b644f4489f9af21bcc5e382a5118a213476c88cc85c70b8c40548219bf6155c2534151824a0e1c0a885cc87674094845912c866b0494812833520420c54871806b0c5e227c12f896882a304941c3806b0cbe0e14317828304fa09c42518e5f0cbe18bc2cf8a41177a408435183150cbe2ef40a88519212e41b40288a4310420e641d9858511b920861ce8cb71bb638146de829b000e083c410885a94870e9c1ce8f230535290632f862f177a197c3178315200a438c28b847312d3135c81d861d13ca03747968d008fff20043ff880491ef200c290489f8282227a381c9690e0623da51ac4ff1c5125a671c8c3d087638ea40ec81d198522d6368856e8e0710f421b8c3e870314543a88e3a867f367c23d433b82ca0632092c703062a3a0c1198aaf024a411c4e8806b0702045412090451b1218bc74588b512d2068c06580df067e173432c8157086615642f0856f19ca13cc19d8425100a209441c883b106e179c6a2433b884a19941f590a1067528665f48a191b1926466898d108e0704942e483151b123a0c5579045208e171c1198f6d12d21c0a410c0df1e6239523dac99119791c0e13f87510a2a095c41e88211056467c4054381870204922abc0df1b0d0fae6918a828633187430d83f8832b16bc2e64125a04a0c64092802d0f6a05941f58e8304fe06521f5c55707d6409418c812500d600b418a87b513ca12f438147b580d60c646b78a348aaf0fac8128319024a35bc0358eb3005a0c544f284bd0a62155c06f88b487d70fac8128319024a00b46b7831500d6113c45a80db13c90fae741827f06320fac2518d6f0c5e287c8668cc2857b465415e463b8c761ed45404a0d917219524eac6590add204e45c8a0b180a27123dac401080a296231dc403080a293a18cca0d063111460a989ca863318ec03583151d062abc8228233048208fc18c865908a21ed40a28107207e311c2b747b58cb2191c30e8315155e27447418225204a422c26b801307f6095c2c987ad0f7e417c4084451862a2abc741823f0c760c642848145020e41147454319862a2abc4e88e83047e09040358451063205144018521020e40fc06e8257085a1d441b5880a86332abc8128e8304660c54228823f1cba135c8458013208a0c641fd87c71026417c3da4881908638c4422431988a20c62171c8811322))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118e1d38c8513a50e961bd86f686df0dec70743158c0e0c52153d05b054d0d9e00a83668493092411b803086d703f4595436580ce022c23f868486b30b246e1433181560742193ca03114e0804558431f986a30e428f8bd8859f0854036824a858f0cb41cf426f845609ba15cc65d1a1509be036891e83bb04cc8954179a24a0ae4738417781d20b1a0b8c1791f8505b6533884702e205b40bb8bc082e3211c0b88bb6836345a42ac419b9aaa350a0a0c1410362425a09ac0cb1f7902a62198431019a1b2203dc633146101766568ba7087232aa021c489090e38aa003c2c9000d0026004805d008601ec18d858480f717243ad885d16f2199c8148cfb03ba25e2021c05d0012010c2e6805d001218cc346831d0152051c03d91070157118c7b4407b80f618cc18e80a9079e38a435e8e2107be37541a0836b06de35da054c6330b5202a42d684a281530ab40a187fd20f5010e054875b10ba010c3ff8e2881531a3426c83cf19f617c40ee83cf19f621d46bb405d8a2e172400485170c66144c02e80a91fc204ac18d89a08153017428b8633001202a4633804b055a402a054c5170a261a34319831d0c52137418d8fc507da162202ec7c70012145c289805d026a02ac05441358d1a3f947ba8fc480bb1f1c004851700ba02a428985170157190446a84a2815318cc18e8057051227ec7808fea80bb002428b868d0c660c74314851309461a8c193805c80f72fdc7e24043a05233ec19886b3085220fa004c0090086128a03bc1751b25010e13085cd0c6618a412e826d04d23d7c0218147059e014472e831f0285010e13682691ebe09cc14e826100f6144c1e78d9119f642f46db8c371c021a2c14f804301da01dc7678c8a80f709a4139825d00f602ac451407b84c209b41348f5f0d461734319862904ba104c72e805d863e00c2004c4a304c2173412e87c704e609b4134805d0a260f3c6db8c371c0203b401c80a90366183c09a8d7f0d7a0dac3dd807b183219ac00481c70d360d646b2819b1a6d04d67f28d3704de075c6c840a9828e42f467d8d9119c61c843d0859305e61bca04fc3651b650176134827304ba22b472e805d094604f4054405d8f8e128c12e8e5d006612dc2a784bb04c21734319826904e60d04209805d09a201445d18d811b823acc19f813506b20e640718543187234e47748d6680bb104c25b862d0c661894225805d013e12b42a783a506c632942128843077e150c50c848b18221ec2456c8ad09450e9618d8bad074922b605182610b9a3f1412e86a30b1117fe24885fe863f0c7c74e47c786e6220445685cb0f8e14543a88d27028e25e467d48ad8b960dcc28b875b0b8e0bf23e3c881115a0dcc2e387c6915b172c28b82350945228e02e8e40800f001c6e145f18a9e17c471946678c3a199a220c4250a9e261c456426f9a6e30dc1a0826f19f6110407e8edc8be3150c4ac811d0be1227e6e884851bad1a1e16486869103099c83f85cc90eb0a7c2f4868a908b0a7c8b1868a9087153c212886f144a38da410cbad0399098e14b82629027135c2078cd29023188464b8e5c901b15047cf42b788220ada401c133082244aa3ffcfa7206e10c41f885308def18cc37b47c784d6172c3e347ef885236923e3c8b91da908d60098cf3046a44c23dad0c906251e4e2ca83128e9b0fac32a45858c6a1612384c8af02422a2a381c8f10242213237bc6590e99078687781e10ba51bce39f87ee867f0cfc25141b9811a0054013808f2242092c0dc46df909a04643e346b3989624fa133c31b076e099a351c2ad06ed1a5e09e8df109b90ef61de83d68d1b18cc31486678c42189446c4661880a25022d6c0130f26104c09e84de8b53005c6ac86251341169e2808e8e88f739f47cc847a8b2708ac179892080df1804037442f8b16284c203842e8b0f43bc2c990e712ea08ac48340a9882602a202bc0570495161676b8105134115ae6908974815702ac7204565852e00822a2c0150052107c6f7431d80560c7412e89a089a7039c7d6449b834e0e8a234c4731cdd0ec609e83b088af35fc6648d8a88a309ac14190ea81b312dc06c444d80ae3e3c0a1442f8806287220ec8111032100440243f9901a1ffa1f9cc7f126d0ece07b84a6871313646ac84d7215e050a1c3c4111145098e2c38262802712e4009438580da3e12034c09100d10e06851891a852706cc149435383aa0d4a1b8cc59205103668518df901b10db61cc81cc86cb2ff421c8db4866b179c52d412f814e04ba18ac31b22ae0e7a110c0c9034608840e643138c4238fc26e42eb89b235646c14263863a098a16ec7930062135447942b7842638fc77f42778cba15bc1e981f30ab1090636f8fc2847f2a142148a20846710a446741839a2e0e7a09cc4fd0ac904d60af8256825b38047148d911c4238bc6ea8caf1a6e0b24033847f1df9014e7d58052825313dc75e4125956622a41008a0480db0494812831500da0b741b6863504c23b5c75c8545020a08cc11f89a10b5a2f7419a8238824b0e041c3812500da0c4c3198bdd1bba0dc409482b6824b01b41c2812d024a09dc1c0863305d60c4c16e83870b9609043178fcd06ca08cc0c09025026a1a348308e45030504960368385025a04941c0412d870218cc1898387025a04e44d0826906e10496319838704ee04921c2c38108ae) (ReplayFast.packedGroup 6 0xefc83140d589ca374409a80410366156c07180d5013612a433d40d588ba03523b1c48d0b37000c25344a98d5a1bc46be43ed98ca03947e4435d820a01b48d742a1820a012c0be82a0856f11bc64e41359afa000c15b8c6b095204d41f6835c826b166c6e7800308b611bc09a8c9c86bb166c6e7876307be0d723b1c2b701c6000c6358c0b0b36373c01d80eb00f219b435884f3022a3af420444a9856e000c1a68c0b01d612a46af87630ede19ac3698e75094612ac8178dd7091a374c6e8845b1bd51dbe2cd8dcf056e0d34605803b01c60fb403c4763839a12a62cd8dcf056e0d34605803b0366038c0e38c9d026a026c33c866f07da319209ac00308b6117425481351de6374a1f6c59b00060fb215bc0031cea375c6ea8d7d0b36373c071800309c2374473e8dd307c2120415b8c0b007610f40758079144a19ac28d86d3088e116c7cb42b7856e0f3c0be84e31a3d166e2cd8dd10ec637543b787a789c2375a3b7c0031ce91d8e2518473056e14445a78d968dbb062405f46738b2a132a2fcc86f084a37622cdc2b700b23d6c1f385c7086114ae2718f9b1bad10ae27084e51bae3c9468f435d9ba20f8406a42b789460d7415b8dd10026399a15bc35d1baa10ac27082b71bad115e0be8e6a88570d746ea841589ca347a1aec45b09aa373c1a68c0b0986000c6be835d07db39b486c435d81d600ec07180790cda1ac43a184091ba20f7473340e381c635f21abc06d0f8e058a109c1470286042c26b413b820a1bca071c1670006038c605813b1a3e05a474a8cea8277059c5d680e31816059c001813b04250b3e00182138dba33ac0018d5f036a01348838da9193a0a146e48f091fb6373209dc16701c6302c02580030105038e10980711202038c09d807106ad038e03880e312010a860368148842701c40ba8ceb1202059c18d8f6c81e303c40e641f98dd2357a0bbc19f1bb1038e0b38bac81ab39f46e9409d830a347a001c0f501ee327460581f91f86000c6ec80f7181635f407a8c9d01f2372407180cd019619ac336866f0cee084c1ae807d1baa035467582a11e1e302c0308035010a436444f84d500b234bc0bb8dcd1b8e02746d48f61036e0e646af409d8f62166c22d82cf053a0272150cc0b00fa375401a8567033e436402c84a308b62ffc04e8da9053a0a842cd82cf1b8d01f621e843b1b9e01f46e8435d83b60d746eb8dd5087a10ec6e782e79f3a3742109c003042503563368677037603545f58c171b520a741738dc686bb076c0ec8dd7085637320fcc0f7181635f40648356800703dc60580f5193a00d46be80e300060d746eb83ed21b207e403c8167120205d47928cea83f30fb46e8848706ba375c07c8dc9059a03dc605806101ea32740428d7d01c619ac0fc868103aa357a1f6c35d1bae000c6e780f91b920b3407b8c0b00c203d464e80351afa0fb473e8dd30906117477b8d5f03f23f0a1aec00301f2372416680f71816018407a8c9d006a02146be80e3019212240ed8c0d0cde0d7486c8edf07db03dc06680c902ce3ec4480435d981635f4632835782ce24040ba845683f319b433b866b0006373c07c8dc9059a03dc605806101ea327401a80851afa038c0fc8d2f0d0237340eb8d1f06ae11746e990350366305c10c4357813a0a8410cc3991b8d07e606480cb018a121c2418dd11ba639cc29682ab1d09000e07c8dc9059a03dc605806101ea327401a80851afa038c5a78f991ba2121c20a8dd508764764335866d0ce634bc34086770d9a37340ed81d503ae375c6af8d1f000636a47b082a503f1000e07b8003032e2eb2001c10d01ee03240628b5506ae0d747da83ed043239fc001852b0ec510567cc8dd1090e03e46e482cd01ee302c03080f5193a00d40428d7d01c6032420a8c0d0cde3b7c70581671202115e7808cea882b35f40ed8dd70ace2e7a0f0c57503c110362e48a74856f07c42de423d8f4e200443d81191261084e3018462834b1dbc11e901f202e041c047862b034a09242068ef5073639120d2d01f202e041c04781a5082a3ebc10941a59ebe0b6c80b808f056e02b40d9829d034a0a14155828300da172c22b8511184a059c2fc423d8ede405c047901f020e186c64c823d0427084c20682970061228e0ec868088af407c80b8107015a17740d5845690ff3ac40e2485d852e008a3b7c23d0edd211e56788439172180a41fc301055520261b9904a8ac315840e547fd992217523c6c4671cd204442518f91083242bc87c878c8f7703ac77047b18b3610620cdc19b1e7d1d6e1f0845d0b8226dc04d4703891e4262379c4d51991096e1a081530c8a183c12d82871ee6313c6d081751a11096e3228d4e843b096c10e8bd08d93006488446bd81123efa359c38b060e1acc1358e748d67428c7aa468d850a30ec2d1826d181517c628d854e8b6f297c8978a648b531c0c45b459386e6440a2c4cdbb1c060a946594585827a39722a1c28b239113e60f98f6689a319647314463948e118c2688f1714651346268887f09f2143c28485b7101113e632c84631e81134631485cb1476196467285cb08c61344284900f145113462e58a3b142a118c51084b10cae37a429d84f91d922022231c5cb147613444c783ab13a601ac49e84631c8e236a231c4d1131e0eac23144d1874e0dec3198d811d7628cc7b285c910dd)) (q (ReplayFast.packedGroup 6 0x17446e780031b9209fc6d490650d8e1b9c7a480628133375c04c8c0b03e6000c2478f671b8e09fc1428da91b9205e478a8dd882f308440278dd3008233ac00185d10cfa3dac64e40998222375404c843b06790266075804119d600dc6eb81f30006123c7b38dc7022237548ec866d0cee05e464e81bb0132305c3fc82791b9105e633586bf03e6000c2478f671b8e013c04688c11ec61c0c14e90d7058a0a42088cdd70006123c60d404f9cfa0a0464e8d7d008233ac0dd81111b9e011402780e302fa116c0bc8c0b21b20fb2140c46b02f9026e020809d013613a41678d1e8297146c22c41359816031e1428dc8809f04d40278c9d08d6010467582811b9e12540638d5f009e32746ea814b003601242298c0b0a3610f43748d7c82970a046e7804f193a000c05881b31afa01046758dd5018e357c07f80e31f1a1a3c0a54281818e013c64e80410006072c7f940c7809e32740638135826a375a063c52d0501013e6ea804119d6025401e8d7d01ce06ec09a8dd7009e357c2968e691b9e13140638d1f0eda156c2d540c783a240d2027cd7d008233ac0dd8dd501fe07540a5868f0dde013c6e786a91cd21a7406341f9808233ac0f481f91af904d66ea84e102690cf67cc8dd0856f36a41528dc9008233ac01e80e3050a128c605845b01ca3e9215ac1451af9082e0208ceb01c6347c0eb820b08b62f0c21186750ab61b4c78c8c731e163742105cd1f03ae010467580e30416373c22e84230ab606da105cd1f008239ac7cc81911ba23fc47bc41b780063e5c3e18f7a82f3116c221846708d605e46e78c9d0cf61ab41058d5f1cfa06da105c04119d6038c07f8c5b1cb20d4a0dbc1b703da14b479c41b79ba202746eb417d8916166a0a2c0e30ab6159c10481db1bad013e0208ceb036a03fc0718dd5028a3e34605804f1b9d05e60208ceb08b611ac5e18c9c82970104675869f1edd013e1f4804f17f105160208ceb01d615742fd8dd71b9e3e747348dd10a3610ec37441359cfa374206ac0ef1e990276274809b175a347a04dc4e109d202746ea404181363744246842d0136374406a814500820fc426b814a821700ec8ec409b828a375420a8135013603540a284d7021640ec2618dcf1baa10dc020855b01c6000c6b68d7d1abe13846eb8f2102fa302c01d80eb00f219b433886b10d5a1d0c62d845b056d026e0208179193a026c1ae8d1e82f305146ea841501aa05146ea8dcf086e0104071869302f2302c6e980e508fe3fb42cf85f882f305146ea80d51b9e01043498c0b09c2375c81a84988137051404d40d5828a375402081350ab6038c0018f991ba2019c6318c9d010a04446e9847f02f203546058c6501ca19ac33884e109ca10ac3568dd71a3e123c0f88d7d103a316c6af808f01c20efc16288a31b9903567cc80d51ba105e67cc8dd1028a375421d8c0b08ae1052088c0030221052e036814a828b05140bc81b71b9e016426a83e71eb6106c2ed847a836f0ad4001813518d6302c0bc8c9d006a03942ad80e30ace35f46eb81db067a374c24083e108ba06dc6af83df041611bc1bf86e288df0f146e98041088e146c2a881eb1b9a0f1c4fd8dc887bf038c355837f8cde3f0a0dbc1b70eb50cf673e8144856b000c09a8145169e15b424682590c9d05e6001813500822d3c880833d08dd05166e881350ace375c0bc8dcf028a06042748d1e828b01046318c9d09aa016409a85671bae35f4071837f20da05142338d5f224e374c0db851f0f5505e609a8d7d0ace375c0ed800318d6302c075889f1ba2019c2ad80e3087200ec03c86710cde13a43568d1f041606047d187071b9a0eb4342404182f2373c0208c9d1afa071c6af81d5026a06cc2ad80e300062d3c15a8c0b007603ac10486ab0cde01e421e90d91baa12346d584a6856b010464e8051026a000c1a68dd507be1234041817d1a3e129c5a784771ce20ad21efc34d1baa010464e8135169e37441ef847709510f7e1a683df1ba912a673887a687bf000c27086d11bad05e60208c9d1afa071c6af81d500a206cc09a800308ea3e640bc8c0b0dba115c6ea84a71a3e123c15ac4e31bad05e66e8855b01c62d3c07582090d561ab433781791b52446c89c843b1b923754150cbe31a0905e64608475169e0ad415981791b92371c44f8cca80830f7c6af8d7d0542302c0208dcf026a2d3c2548dd509aa34142398597083112a604780e50366156c07180031f32374421d8c650cda19c433b86ad041215740ec8dd71b9a123c5fd8f551b8e305c6e443df812a35c2150c0411b9e000c36e8dd508ae347c1508dd107ce14aa150c0411b9e035622b8d1f00061b7404dc4e51ba9010602080e71af9010609a800301aa37541508d1f18d601041fd81b30ab6038c0018c0b1afa026c37842a181aa375402083fb026a06cc2ad80e3000604140c08f211bae31ac6058d7d03b6082404dc6ab0d5219bc33b8c650136436422d908881ab0fec5a784f301aa347c1ef849918160a840be91530cce135a24ccd5f026a156c071843d18ca19c43568c5b1af90f7e06a8d1f036635f424c8dd1086e0f7c254845b08ba374c33f8c0b0cc6375c29691288cff05f45d644a98082038c1f6867f1816130c15044999afa023c06a8d1f008206cc09a855b01c6000c3b1845b013619ec356820903b607646eb8dcd0932) (ReplayFast.packedGroup 6 0x374c0208ceb01c601240018c9d0a7a0432001c0b1013200340018dd1013a0112001c00300f9011605b804119d602646e78045001a076c0278dd301c6040c1b2866f00f10126024807d016e013c6e980991b9e0f840208ceb008a003424081db01c6042c64e80031ba2040c1b280c70cde1b84223840100f301e404d8c0a8007000c5a780fe82170f8422e8bc3136e111a07fce670036123439680fd88ee096481640c7816e013c6e9800d0902076c045806702061a0a058c049009e374c04c8dcf07c200340208ceb1abe147c60186a50dce170422d845d080232743748c0b03961a52024c04119d602646e78045001a013c6e980e30092357c07f81b50a3e031c091404980fa02646e7800d03b6013c6e9804119d6038c5a7810b0ab6043464e80b101d603bc6058dc900920a82058c0e3008233ac0278dd3001a076c04c8dcf0216156c0868c9d00fa02c468f870b01f9043622e842281fb156c05b804119d602646e78045009e374c006848103b614ec04580e3181601843dd8685036619bc6b680790a62436425e8e66816301f4085856d0ab6010467580991b9e01140278dd3001a038c0018b4f01fa1db40be81b3193a13a46e88e67003602c472f80ae821702dc0278dd30132373c1f0804119d60114006848103b6022c00184a30956116c2468dd100ce040c34286d50812027604e90d8820703ac077813480fb02dc0278dd30132373c006848103b6022c0208ceb1baa042c60581031abe01f45a784e120c637442468e6708660fc46f3410381fe06d428f86ef018f2eac60140b78132373c006853b009e374c0208ceb00060b140638c0b013637442468e67086600a41f880e1016e375403e84db0b9213140f48d5f0a72147c53840b7818e302c001809b1ba2399c00d8083058a123401480e1009e374c5a78185016e357c10581eb193a373416582d91b9237641508c70816f031c605800d0006026c6e88e670036020c0c28d1f016e013c6e980991b9e0f840208ceb01c606d428f810318061b9434d85c10d4e116c0a281b68137026c00640c780e202645a780c721b2123421985af0b66376435d82d905a637341ca8dc6818f026403880c7016e0b140208ceb1b9e011400680e3000601e433886ad022237442468e6700520fc4070810d031a05dc15a84dd036601b411e4177894a0ddc289411181c602dc162804f1ba612047f6859f0bfe37642f58462821b013c6e981e9209a07e2063cc0b1b9e010467580e31baa065c262843d09be200204cc00d0132347c274833c8133013c6e9800d0902076c045804119d6038c04c8c0b006e03ac0638d5f03d23b7c0478003058a03842488dd905b20b4c10c8dcc81ab116c25140c798160104675804f1ba636bc0064099801a39ac0c28dd509c20cf2006c04f1ba6003423f8dd1090605da03ec04119d63754262804f1ba6038c68f819101fa441c0be8c9c801b00346ec81111baa031c03e8c0b021a02646e681d91bae013c6e9808b0082000c06a8dcf1cd606440f88f9d0e8a37446e388a100ce1a24366827f050a36a45928dc881ab00346ec81111baa031c21b819f1ba1031e0068dd9013237340ec81111baa375c0278dd3011601046758003018e302c01b80eb23b2075433686710596228433b86ad1b921d140bc81ed193a357c15781b50bf623046e740c781323734086820701aa0b2c06342078222375c0338dd11baa01046758f9d1cce373c26d84c50ec103566eb800d1bb2127404c8dcd03b2013c6e9808b008233ac00186830d121a0433b86cd0d4e05e464e808d009203540d981b5015e357c14e81ed01c20b843658dc881ab07640278dd301161a0435380e301aa031a0bcc1d9008233ac07181bb17d60354103829d1b920f14634400d813237340ec81111baa375c0278dd30116010467580e30bc60b640068dcf02f2327401e80e7037608440ea8f9d1ba2019c1f28ef91fee1a3435380d51b91075603081d4842300346e781111baa375c1088c0b08760b9a108c179193a010467581bb01ce00346e780991b9a0b640ec8dd7009e374c04580e31f3a374403386831dc219dc2ad827f056e2faa0eacec723b105e60068dcf1bae000c5a7848f118211d412c8e710949003604c8dcd05b207640888dd5009e374c045804119d60fec262810b181600340338dd102f2137c3b0417987f605e20bec45d162900360278dd3011604446ea80991b9a076416c810b18160fec00684371ba205e66e681111baa375c020828509be37241e98fa7078e1724786400d809e374c04581111baa02646e681d905b2042c605800d021b03bc063400d809e374c04581d905b2042c60583e1008233ac262804501c61a143418ff70d1e1b5478286a70812116c22e8c9d00921a546dc81b3053a03547c68dc9001a423c1478dc68217018421e80eb1d8e042a04cc1111baa375c0278dd3008233ac00181f3091e3d9c6e380991b9e011426283e102f2302c0cb8061087a03ac085866d0cde1ac4204845d193a02347b18dd90d7a07540eb8d5f1a3e04341df8fc682f3010467581111baa02646e784c51bae013c6e980e3000605e46ec870d1ec63274047845d162a03fc6af4179808233ac04c8dcf008a375c0f98003091e3d9c6e3804f1ba60b4c0bc8f55011e02346af81c907fe327437a845d1ded05e60278dd31b8e))) (q (q (ReplayFast.packedGroup 6 0xa041478aa32186262a147caad11fa28bc7fe83a71b322a44819903b00210a061408c5515590a0662a828e84ef08f41fd8197026e07fc2e5827705020a3e56185411c622b02140d13d21de241a13bcaad227a23f211ec65b2095064e0c9865b0c8e187426b86291f6e0cdc23483b2832f196c323861f18f62b3209bc06d026d064e32d86470c3a2e6c75b8fb303e2014a09bc1ff0b9625bc0c9813712a2196c323861d09ae0fec693874b14c60e241aa8586832701b432d91d303c104de03681ff0b9624e4819896e80a7196c2b740458cb6191c30f8115067201140ff80531272011432d86470c3e045419c81ff06ba014c4a884f70b961cfc4b74053826e014a0c8c4fb1c65014e1ae80450cb6191c30f8115067207fc314868b1a4e2ef41ae80450cb6191c30f8115067207fc3458d270322206c41784f50a82014a0c8c11d0022150427e8053980238ca022c65b008a0454323861d00a61364008807da22e203454440538cb6172c323861f022a0ce430e8d2709b201f4029823d0e420a04873407d822a196c323861d09b2349c2e580450c3e0ce40ff807d10ea08f41a4872080fb196c32383550c3a136469381ff1d6e06440cb83370ade418c04082850d6a09dc2a683d307fe46ac7b38f7710920fac46340538cb6065c04088b4808b014c0228d270cb6191c30f811506723adc2e5807d023605f40cb81912282418c0c9407d90a61dac42c4053808a349c261865b0c8e187c08a833903fe048408e85cb00a61eb443a81450b49014e0cb8285209101160298045023a04dc261828f0b9620cc1c185a6808b011432d86470c3e045419c8eb703c213d42a0807d02fa054c81c8e3280fb150427a84b1008a045403e84ec83271ad41ff407d829e064c32b834304e63752029c65b0c8e187c08a833900a6445c0f04053823a04dc2e5828f2066445c41640459d6e01f41a9836f0242196c0ff804506ca191c30f811506720ddc2e5805286ef0d24430436f80fa0d941ae83531d6e268c43181190fc20dbc1bb9145228222ea1bbc5cb133901f61b2835d1d6e349c03e89a306df445c008407d9a4e04dc1b283531d6e047403e87e486cb0d741a981ff1d6e267c08e81370fd10d7632d86470c3a045426c43538cb6191c08a861d09b23adc32d86470c3e045419c89131d6e196c323861f0672244481985cb122d04de32d8eb71a5a45fc89b407d823a3adc88b87eb227634b2029c9170242219a009cfc11006004c02984110bb604dc81d807c869701b44bf423983ba11d47294109805604ac0848238868b34445f6816b19c10cf608e8c1c866315048a78a1681ff06ac07f42e780da2542170cd2b15690b4e015802521563d72167c02f22e90ade1bd85cb00110ad60368392854301b400442138426137a148c2910cb218a472f4291851e1f142e488d30f810a3e403880b0b96202c147865b071a1814231428f83f21fb423191970fbe179c32a91a3074e4162140c721080610141fc88830232250202cc059055a050c339901084230eac7ec83cb05ee0842137c61718ed0576087815c846b336c11a4259841e216a116c38f0a1e349a114c11921f908662d08344841731ec89a909683f307e44e7820b1312099c51e420b8432082c29d8a3d03f2273c0358937061a15045168ec91d46201210cc20b147a07e44e783a70a820864516420b83f2273c0358937061a082c43e82292162286a114c20b03f2273c035893710fa28f42318767218a20141c7850d125e298c51b91171459082e1058a2d03f2273c51e8657074e08661c6826a841707e44e78a3d0abe13d450d8be709fa20120fcc20b1312118c0fc8d4d146d082e231821906360e741458a392316082c51e4219874e118c64581f9146d08461868c0522463ca4749848903b6450a105c36f146d081e1b98ffc83f3172451e41eb936a0eac4fc41e192da172c49a81e112ce2594469896a83c317244b641d58606164a0e0c6db10a106de22185d28203040446241a1a18605f20c1c06d02fb05f43e98d6b1e0505f63ee81830a1205f43ea85c90fae068430e871309ad06863ee81830a1219642e490f50f921f5c3ed8ea11a9a1f2a0bec1830fba05f43ed41838fba1f340c187d520661f3a0c1c7cf0f9a13dc3ed85c50fae17a421481a10ffe060c32284251c9d06863cd87d083071f343ff87d708521f6c2f484251c5905f632c850902f217143eb4179a25e14ec2b74177976607020aec34b02c1051611e84290d1504ee4158a710a0a28aa09ac31b0305048e2c0859c82230eec1ec410d8056400a085c779158d040e0c0813a820309bc4e040ff8bca0e8a07ec5e703c1038e7b681a0818f01b448e40bb89ea3c0a05bc11b0232244a058c1cd0b7e03d407e409da20e0cc204dc62b2135026614a83b9074101f66c580af1b36057203cc1992291013e05681cd07160c0c05d82be809300bc00d824a808b21ac2f4886880833dc461d401194f6004402289de80230f140248a7b008229d40368011129901262e48a7a808b29e432d840d071a3cd2020c5cb14e5004653c89df0022266c18d80408023469c11682290456439c2b987750eee017c86183e3020200443618bc5051a462c53b40418ef229da006ca7514f20104473800d14f5010603691451299003653a85e91daa3212001cd7d0132373c00681db009e) (ReplayFast.packedGroup 6 0x24631586290329002e0cb800b0c9a041423d80af0122123417f8619055e30a2057c00b1cce18ac3178049015d04165f7800b85062dd415e8439050601c40d680911e36002c866845b020a0904125cb7308ea2bea0f4c6291d4904160b38104835b09e414e81e9050a092c7338e7d1f32183c00d859f015e2b4c56d8ae715d640b422d826d033e2b7457882cf221a2b7c78386b6815f092c7cc82db1cce006c07c86290c5a19341418bef078211ec05781ad02ce1d4474b41ad8366156c5998619041a0f140d642db807600e45a0424b8d9e3c6a0f4c1e9053a025412582db0122193423d90cd0dd9092e16d80910c9203e414183091e36002c1dd83d683d307a4151828316b907a61418b3c812318ac316862f004e024400a8029011a107c0f4824b08d60b8c2378afe85c718b4315864d0a8a18a4171446f96820a8c5af446b83d218b431582bd0e6e1cec878873283d3193413c888c838f2dec2748b22820b0414235419785060a14571410595c62ccc324862d0c9a18bc231817503d2065c08281c688d72ccc324864d15c6118c0ba8f01032d118e5918ae302de2cca22cc5ef08b1117656085e7158511662f48ac488af140c215445380da1f1a215c53f0abd05561d58e931d4605541e49123180a0b5c077854907dd108e0ab80a2881715cc02f901909ce448a15ec40b08c617243888602810b35340424237852e08dc15e4421845636d220dc6b3200d10566288d5102de368a209c1670de63b0a207cc05224612241d5830d07920f2c7948e9301de076c1df440d8b8e443c1d3874c8813110c2eb43f793d20fc61f885c913c50fc64f483f1139a234c4f343f18b962782091c40f0245098e408823704c5084630a862b1b4d0216042821087df021477043ed810a292a1f4c0851fbd0f9604285b887c7021469740bd810a02f21efc0851dbd0f560428ee2877f02148a143b9810a444a1d9c085180d0e6e0428684872b021477842fb810a0bea1c9c0851dd90e3e652818d0ead0e0e2098e5c86ff204440984d886ef1a84201866086df1434006436d8b9620921b2c5010e7d0d56284800c86a717244ae4317952e41bc4fa42098c920f647c141c79f12051a088c62d0c52145206dc3ef07ee170a06ac17503b606ec0738e0b0ce21ab4104855b0cda19dc06a8bc28163036c1dd81a30222072c0e68e9f21220e82028c65d00d625fc1a9900500a203740d180b080a3071c035897f06a61dcc5558c6d0eae13cc32e831707b203e40284317876e14744e54051838e01ac4bf83530ee61974851831715560f647a8849f00a207340cc8eaa86a72a340e38757023a0d520e3ccd706a60d545558923022a072c0cc83170a49014602881cb0e32066455583171d55014607a875718da13cc02881c70166384400f89cb0a3a2aaa1aec51518d90d565468c6d09e61d541a9c1ab039a460c29a43499162179c4574343a25e022a19fd18d0b210ce6185860d05d7459c640428f86361de404541bd874e3602045c5c7108d02264a4885f012e22da043c479039a074408386f2810b0bac1a9808b01120214036872a810b0224045828f010a3fec39a40858112022c39e8089051e022c043808506721c040fe81bc86730224045833f1d761cbc2e48d4d0f1506f608c81bc81130ce419f8085011240242108348867301b4804874e851f0bac147871b01161c5c804872481170cfc147833906aa022c1ae8ba106861df21aed0011ff61c7a045c3550f1e0d7419f8365011602247fc88d70f0d0d9632c877e86bb0a3c4a9435585d60d4e3ac8ba10eb90ce6175808b01120ce43ac90150eb90ce619f828f0bbe055c19c8ba10e463fec3be43399d960a3e147879506720a3e1a180a306a6405c1aa835d06a60d943148bbd08ce0a3c15f839b1a3218e47224365811602140448ca30f020a541cc8f13196a331c2a7865119890d766608355815a0d4e800808b01121dc21a1c06d06850d262e5878686871ce40ab411b823605f2175c2eb067f1e5419ccba10f390bae0368739029903c600a8cee810703c4041428f81f2128c2ef833e85033c7c161424380623ea48aa423d9bfe38641e38d8e83ff159405141f989be135c8888584832f2c4432741938dbe22da09bcbd705d502de25b8f3a801b0e34006407d8f4602dc431811d109d014e1b682ba801b0ce4006404582ce054c03e400d80da014c0068137008a07fc75b891d02fa054c231807d885213fc3078d4f1eda3422029c06d001a172c4b88975026e118c878880d03c2064c4aa400d832e07e419c813703fe172c231800d047a13dc1f58348801b0ce40cb865b0b96014c53f813703f207fc03e800d22fe0a02029c1370672118c214876b1c520ce42e5813703fe3e9c0298352832f065c32d874883f3065c32d86470c3a135c19c85cb032e0c9402281f9079e349c0a38cf708c613fc1c141f9864a011412183390cb60c9402286470c3a21045d78cfb2026051a0cbc19706720c9409b804503fe172c2a981f9085228d441d828f047a34241a183539562203456243439a4e064c8b0423d89f613dc558819314fd065e19c80451d6e065c11e8c5511850ce619c81370bd2436a19cc1370bd23b5432d83d485a711cc251428f85a642ba140ceb7103a014a13bc60117c1065e02290c2826f172c32d81ff026e065c13b8eb7008a)) (q (ReplayFast.packedGroup 6 0xaf402d862b0c5218b401a848d16e609fc1398b3d0006183c73e842d184a167c5bb83dd22f2120c31d86b708b61b84223851b00162d9402d84f30c922ccc2b783e903a6156202dc00f011a0a1c02d818503d10236046805a80c700e4031408d811a159c37c408d8c5618a42e6859f001e09fc01c800b050e09cc59e8b7d16462dec5b28003091207941f48b3280c7003c309862904e6084202dc00f050e2de201cc03900770a1c00740398072003c07b822e8073124400780f700162d943158629057a129c13f80910b9a2cf45ba82730b3e000c3c28afb0496441c21b8b790ace06140e340358c5a18ac20c864d218211ea007c00f006a002c31586490c520af401c85cd0b3e00ec5708aed15b6016c573843715d212342d785b515e22b748bc80a50f0a1adc56986e1011a03d48c184a715d6116c0318adf05ca1c0c2b7405b95b62bb40058ae10c5618b4326841908ea116c2a282c315a6222c5ff849f094219e48b286b901c245e41748adc807718ac3148035007217342cf82bd007612340b8862b0c5200d401c85cd0b3e00ec2468f93057a003c01c862b0c5200d42e6859f007616bc2da805b087a06b45a991791dce19ac0cb405b891a01840058b6d172e2d5c07682cd04b21e1435b86b916061b8407a91832182129c5c78b8508b6018c2418b610736074c7b3403b857a002c315862d03ee04c407440398c5618a42e680b900b614ec007803b006a002c2cf80d51e4e0a2459e8b3316ca16c45be918f05d200e407581db059a010c213846307bd03560058271020a035459d8b3116e22d34590848922fa0e4a06ac06101da03545968b4b16722c740ed8489017a0ee40b78f7c81ab0354244848116b62e4c3c29183160d035607680d5165e2c6c0f283be81ab03b40ed83bf16b62c7c166839281733c54007405b801e00ec01a80b900b6003c01a800b0c5618a406580df05da0b9417484ab0ace17345a48b6f16b22e645b1859f0f0a1b5c58285d123062e4205cc035001618a43168341231e0a241bc834f0a32159c5b78b3716b21bac594405b801618ac314805b01722d245b78b370b9a09c42cf8b5922f23b9c33591391c1605bc58c817f165102e6314862d03e6159c83583c280b7002c7938b7b007f07cc1e1403b95b21be42b38aef0076076c31586290b9a167c01a8adb00162b8456e878507d22b4c240918315d5003e01f800f006a2b6c572800b15c2016c2cf8ad903b200ec56e878507d22b4c23e80f5230612ac575856709022bba01dc27115c5003e06a803f00b6167c01a810302821be42ad8567001e0634088400f801619241ec86130c3209c41b48f8302ce00ec05c80ed227219ac3388ee70d5a45e45ac8b2f16a2079c00740b980162d9c5988b4d01722c820a0c1150016184c30c81410b6a16c41b4803b0411050600582bd0222059c0c583b5028210e45ba41418016061c5b581411705061e005818716ce2cc45b88b21090e0b641c9418780c244e4335814116fe2cd45c4848707c50506315862d0c5e10647ae847522c206cc89c866d0cee00e47b08afd1e3a2bd2081c629007e18b428a82bd01aa00e401f805b006a002c30c81670c0e061c0c082890b620ed412f810316ea10e45bf8b6917122cd40ec83ec8207002c01a862b0c3218b4326861708323d74233847503a2304c16185310281035601f805b006a002c315862d0c5e2cec59f82cb057a07ec5a18439168210647ae846708ea2d1457b847f03c62c740818b0b01aa059c18881d9165903567908b4901aa2cb20f1c00b16760b2c315862f03c63ad4188897b161507ee0058b3b01da16d42d88b39020a2c7417c816f16590416314862d030e145201fc10500b6167c01a800b0c5618b415e81f7007e2bb4074cb6d171610e45c2841908ea2c0c5bc878504e22d5a01fc2bd006a002c315862d02622b845728ae90596019c21b8ae70832119c23a845b15d62b4c23f803f01d20a9477781d915b104c615e800b0c5618a4316864d087a10ec5c18b6b083211d422d82c316020a941208167026107de56d8b4308762d1a082c035091a0af40828adb02e32d1c21e8f931681041602d862b057a16d42d7848d0b3e18b40828171094e106407a81f7035b002c570843d16d105c615e805b0b3e002c315862d035a2b845b88b4d087a44345b48ee708ea0f9c290866b15f205c458741ad88b6016c32681ad08f507de0fb843d15ba1e1456941f796a61e1457f41ad857a460c86081ad16a610f456e41ad8b3e083c8b986b71dce1b84335819715ce2bc457583e109061124314862d09ee2a3a0cbc6290c5a10f489c8b890a0a06565478a8a820b002c02d85af0b6a167c5768b6d17022e5c5ab806101da0b2c88687850d6e1ae458186e101ea460c8609089171e2e1422d83e10906111c1d9839b0a362e540e98f3a814b002c25584a3014a03d44458b6d16ae1e14581405b8c561c1201dc1670016062c0c38ad5161e2c345898b27161100d613e826900762dcc571806100162d94076862b0c5a18bc00182c900b61ec46768b7508b6119c125804916ee00d414e847f04823bbc59981f703f6303a01dcae3007604145be800b16ca18a431682690006065415e843d16f239f4288851516ee159c0b3848316f62ccc0ed83e4832b18ac30a86130c523a9a082c09115c62dd4057c4390579) (ReplayFast.packedGroup 6 0x31820c3c00b1a0905fe0058e6e82ef002c10f4171801642320b7c00b1f29056e0058e7e82b3002c738413b8016193a09cc00b0c4d045e7b281390691040e780815f09761372071c2ad1935027e24483ee813b0e2c135405d98de07c42858df4808b19740764039808a172c01c810313e600e408189ed008a00ec2e489ee8077234c15e403982760174022803b001a14241168039057a464c40a405d807601141c690f30072116c32d8ec121d2045c0d3826b073208b400680e30a1201ac04e82bd194a104c6bf845f20fa30c4733805d0802260c04f82a311c900e6022806b0cb600ec08b813b045a05644c98943101e0c340a98039068d05660058045001a142401d822d00d6196c08b8ce51a16256c4d48a69233a209209dc00b008a196c01d8bbd0945045e0228267008a0af4081811713de04ec1f885cb0ed627b209dc103008a0dec4f9811713de1bdc88b89ea820704ec03681590206256a0acc06d027601144b081590bd20d4a0acc13b008a0d4c126813b02b22454022896106f6322c0228633074e2ea20acc06d027625841d5904112e905062f3897482770504082813a828301140a081591d76056c1be813b057a011454a854f04ea13ec719850d06ca29ba0adc14102b204ec0ad860905e6469c11282bd22c605bc74888f9008905be01d8403080a29246bd88e482b701141be8ebb0076143485b854f07f6172415e90e7152209ec0c84159828226bc0228d6902b2445c4d34159808a3b242e4853b135e44bc4d5413b820604ec0428a9c827701142e5813b135105060ac83250076428c02282b70281056602285c9028204ec0ac82bd008a196487a8aa70a1243c45374159857a011432c90f50a12458c55090f114d505060a083ab02b105060a08159935e45b44d6414182820c347514141904e45b4414413b82060c6c54d81170ef22a6208bc5c90089040e2e5804481ab38b46bf8430811b098431a831b0629011615e80d5153e011404640d581aa2aaa022c045155503f668c82dd083d01160058045153e176c55485e70076069447d80a31cde451c4fa40d58b8e210a022c03b01aa03f4554403b8206045c02289b11556021401d413588020af2022c10306362aac0228aa9208243541d38607108d040e09d804502063aec09a8609135d04ee01d804502063aec09a89af0cb20bcc45e85cb1352172415e89ab181203b44c941358206011408b830d026a226c8588a6f218604545cd83910c3a134209ac03b010a045e03680450206258c75d8116823f13dc15e403b8076047c4fa4045808a1d5c1b68045105201b401d804502fa1fc409a80850fc504d602281030eae0e9402288150f5601b40be8e0d0263101415e4045808a0af205cc079037d0236528840321de2aa2022c0450172173402281311556023455490c5208226c41d382610c6a04d205cc08d02620464643803b008a040c555808d13ea07f40988119017201b40b3813b14a2071404a809711f6177455482c106560a2c3068c8082771a8c67984110bb601d40ad856d11ad04c6036804512c502e6022806d12c6059c046806d0526011409d8c1f14e1023644e80458172011427f85c90c1e225c2148e2904b63352022c103017202342e48cbf0232172c02290c51356234c4d740459352011454c411f8b9200ec4f7916313e502e608180b90a12047c0fe88890b9640cc44a411f8076172c2e489f313da234c4f740b9811a040c28480b902ce01b40a3864519bd0236036810310ae047c284808c823f047c65f8102823f01b408bc915007624944b085c91a9a2572088c0ef05f50416205840e820704140818a95007627ac036808503c104160828103022200ec08b89f30b92445c4f7410382220414081803b00da24544c089a7135e08044d691511d520f3445e83a705de047c145918b1ad1047e1ce83a1061606640bb8328822f08048704111820a040c01d89f513620eac7548a96820b040c44d806d10ae219401d808510e1040e0888105113a18cc081831b12f904160888105074e410444c4111820a00ec08b89f502220e9c82089f0822f0c6c08b8a970c6604c40828117074e410454941178282041401d831b04023aa41d383af075a0e7c1ce8199051604443bd8aa90bce17540df83170af615f408f811705ee17b41ea411186360e7c6b686330221050601d806d124a07844b1863306363aa41d38131873e35b4088c37b06c5041601d89f3152a226c10082751cf60af2081c37b113903b60058e5e814b1974103403b814a099c01d40b98232047444440a5814a00ec1db8aa900da258c44e8aab06360e7414585e723461ff454f812102b217748858a70814b23ec03689630076029454f828f15510296115904f20fe211a01dc06d0076258c4d880b9153e42cc01d89b1014a227403689631552179c0ac914101d3430c08c875681ab01b44b191a911f502e601d85c7108e458c052c03b1555024660482bc8077003401d850f0a12024405288891332431440a40a5807612c400684f30a1e14240488ba5193e1eaa048c06d10ae05f4046d0d3129500ee01d806395460af201dc03b06de01b40f08893134e3284008403b8076016e2a0800d09e6157a01dc06d03c2224c4d390c5104500e61d391ac806b0c4c2c08583082e082a007c0fd0045002e01d8063001e002c5b2803916fa)))) (q (q (q (ReplayFast.packedGroup 6 0x5541e540fd80da2522071cd8f0c8a368204fc50b0ead01a64a4822b11c5013e191849a803f03f402780ff096e01a404f85dd003e1e5c09d865f00da004c071810b0ad244c409b895e80271774285801306fe356411b410b809e027c03480ff00da25d415e900d1cfa03f4457801f141e1d5c0fe90c51392087c42388b9084a1fba07ec04f01fe03f429d877281ff00e42a380fd95a20a442e3809e81b7062c868875703fa042a04fcad1008e01b44ba809f115e007c50781051392013c06d853b0a8e02963b98038813f007c507804f020a272404f8ad1014a07f43ab850b01b614ec2a38a3f0071036e32b8653074e023440b40a587960e9c0468842813f007c5078abd11920266100856280d3243400f8a0f1cb62b42027c06d1516013c4ba87090b32307a027c04f1392007c0368975141e0214568404f803e013c01c806d12ea06cc5458a0f0f222e341d380690ab62b441e483cb0cae2e9432a80ef05e2076c04f4069951602ec55e405fa352011a027ca8b0966007c507804f13920eac036897500be103c18682190ca9013e18d86c4803f09ec04c8045094609ec04c80ad034a177c00f8039008a2af43cb8303009e32e415f82810eae08ec22b806901fa3fbc545409980da25d4457827b013243143ab80a522822af2052c8af003e029401c853f01b606d42b140a580da25d404c830d014a0caa06dc06d12ea430c04c40a5915e01b44ba827b02321d5c8a080da813301b44ba827b139238441db819901321d5c07f88af0452029455e40ff939238440cc827b008a036e55e801f1e3200e204cc3b7003e0dd4135907f0881007e00f80631579007e133827b003e22bc13a81d51391007e13d8797008a06ac55e829f003e091405386691be225d480e812f027a1d5c88a8a8a803f09ec3cb801f01fe149c14b8eea803f09ec0d58099003e3cf429d83fd15a21e5c24a832d058e405c1168b870c3e0f4c897884704e2036a14fc1ab07fa16ec10b801f1dd6149c24a832d039a0acc1d0427b80da09ea149c4ff057909ee0318abd04f622bc49989c912ea0a4c01c90c3022a1582149c063157a09ec457817f0cba0a342f08ad1035643a479787a50ee614ec1a14291a25e211a146c0231a16011a13dc063157a24cc4e4897504eb1e5c07490c50eae40f412c904881d319541d380e884cf01ac4ba40e9813a03a2131ce4d01c10966036824b0606098412c80470456065484382bc84c3243c2f3890c84b3171c45c424d8e7e0af2125c14112fd06a60d480388473116422e4231896e00e20ecc31b027105be81180388217042c1e54129863641547f48c290556197a093c53100710496348803882170e9c04640d983ba394c11c8a268187428c135835f1fae0b7c15540539396272482e8996808b030c18190eb074e011406f80cd01b2366401c4045a1e60c0c87580450142014a022c045094d014e13e8052818743cc8a0830321d61974036804502de014c05084a7071a197428a8336808f2b1c02383330be5011e0238258816307f408c887e808f011c5028789021601ac4b9824d0162298c1ba8f4a8163011c502810b00d625cc126817f0cba02c44548127025206640ec900d024a29640b880c32045049686181c31382025c1db9055024a24120eccac90a76194c2f38ac68253011c502806b12e609347088f4a824f12dc81d8371071204dc2368536824b0ac41ec410b950201b44b9824d017304a415e4047816222a409280b903fa20f40368973049a011c540811f183d011e0368973024a09343c4832b061612dc2858d5921be049c86189c103b2211c023890505362b22023c12500da25cc1268789016222a45648047150212dc28590df1ab2049c861832b13820c2c0ec810b108d011e14e90b11c1a31e4306830f008e08c456386af1902410435f82d1051902e61258125016222a412690c301722702061c0b104c2030c46a40b981720f2a126c0b1049904961e280b11566049412fc5410ac502c60588a0504be0e9c1d58b8d1381097e32b853b177e110c5dd828b19522b1a058c25f0162028a12fc25f04b309645594261920a04544b98f4b11521d5c4408a0503fa091c56440c3896e142c06190e4816301b432e80b10f120984131883f2091098e5638ac904be179c0bf8263021a06ac0e68f8908e22632131c3330ca5098612f85e102fd097e5638ac91e8a3f7212dc71900710966564915b158d093645481150232048441e90df1501092e0368972845b06ac21a83a0840b08b453f824d057a092c55884fb1592099c1028de5156108165018ab1064e081480f813310750936251824b874a2b22116c22d04961774126815715190936116824b03aa2a342e3801107ee01b415e842507d6096440f8507040a40ac12680390356103212cc63306360df411f81e31c5909360a3829f19cd092e2e5822f843e0af479b8846845b2b142e58ad0843f336418d826320cd08467118e1f0a3e35820b7c16f1a29082e14887be84131c8403e8e470f41081e3d690e70f5d080e07882ab00b1002e00586d883f7002c85c405980160162060c00b018107de005820283e3002c33341e9801611a20f3c00b117d078e005844a83b3002c47641d380160e120e3c00b19c907160058bbc837f002c1e841ad801641da0cbc00b09950646005909c831b002c6f3418b8016) (ReplayFast.packedGroup 6 0x86c1214021801e011405a822909f20082007c00f016a128a029ce43108d008600f81ab0746189430f8623063608ec01c84431bc2053c5f28e4305d2170c423400f803e003c0108abf14ca111402780470aea42546e2400f801e405a010c00f202e013c023801f0bce00843b48a528043007c82e8330801f003c0108053001e0c0c55f804f008e0afc2a1801e80a7003c32f80ed00430694529400f809e011c0a8806d036a007c2ba8053038a197c027804702a201b40da801f0aea014c05685df001e0a5c01081bf0501003e02780470332054403681b5003e15d4029808f025e003c29f9085151904be8cc812e80a7372c029415182a2069638a801e82a3023c0a88331009e011c0e2865f20aa466442e812e82a30664027804702a2007c0d2800f1519069613a842a82a314fc8428a4e81c301b40da404f8b8e077c0708151003a007c0d28847117210942bc8d5703d2175414581ed009e1ed42a98d0e83db293c32a84b3074e3e0430841e98522151c72841df81c2007c0d2853b0b8e211c45c8579217616da0ecc5c7003e211c45c8f46829f0e8c1d081f320ad03860a8801d0356053c46b865f043e08a42df81cd0142038414a804f07463ebc3128321047629b468741518116167c45c801f0af20544468414f8356030c0d48039012618841fa81de821b468c02385d50af2211c2eb84430ae206ac0a7823b0c4a086c0868c7b03b2077e2ee8243049237c42ce41d9835618941d1839f05ca028c25682290bfa09ba0a7c409018706ac12240b58356405a028c65d016a308c0ec805d00a2030c3ab8933218a0d82080c05d037201b4125805d037224cc0a780170201076605a805d00da197461182b282bb36640d5405182ba01740c5805081870174036885f002e24cc06141b98cba202402e806d036a005c0afd0c30656272c306830b05d6007a0aec765016a43aa080c32f0572040205ac06d00ba005c1778303060e0c040ae828302be02d445b81b910be0224154828b038606641d087530e0506e60368753060e087413581ed074e31746cc8228816b017418180b5002e430c00b832f0b8e41fc080406980da30742e38047080e01a20afc65d050624cc7c3805d02ba0c1c036875702be129c24582c1050a151c7dd4193979234dc1578d3482bf01741ae415d82ba19741dd8f4e82bb0c040ae90a30555057605a83010606017403685c705561c9c07881b8829f005c86140c3a18621b205ac0b500ba0c042ff88b902fe0c1c14185db050a165c84480c1987602de71280af1c5902d602e85cc813b076420e405d8b960e3402e804506be09ac0df80c30bc1026e0578d8f0df634d202fcbb9015e33e202ec00d06aa17241c6806d002e19741e2814700ba33dc2b3860f19fa412c66f8cf9090a076c03380af17721ad4142827f04e600046788ce90d0e000a02ec3551eba10641c6801700da051c00683c50ab6159c7358c6308e633f466f8bb90002151407381db0992114c20990dc802f005c02e865d00be0e342e4803300da0f5c43a8ed480eb04c489e405f80da017400b8979209202741d382590ca900ce287800c802f04540e8865d01ea011485181b300ba0f142ad817f08ee36e40598033002e0dcc1de845306be0e040b38ebb04b236541068c3a802f04540e8805f01ea01140bf84770166006c00b8db918da072c02e906303be11441d3839700ea0e3c65285c90356172c31e8267027215c404d883b191620da04dc1d90b1901d6636838d0a29017e02f865d0836428c229405f822a197420d81cb00be1d5c552804503a201d46dc816d00ba145203ac05f0cba0114146405f8ace003202ec35500ba31bc3ab811501820a4c02f838f029e2eb409284b50a8e13b202fc09b022a03040ae835500da017463781b50cba1284026904b00ea017c0c9409b80ba0454060815d06aa01b46378757060a433405b809b016a057c73580f709ba3bcc11885471961057e08a815f071d02de05b894882bf057c012835680bb197408a805d05b102de08c888680bb392402e80b682bb0d540e88cd7220e072c5d6838e81830e2c1b980c102ba2eb477d8163230a032406e82c681830b6c1aa811507161d5c0f484dd0c3a189411880c10a8e0a1c16e41e986e60e2c13881e906aa0fec17186370b8e0b7a176c5e714c90b8e32e83550eae04547cc82d105c60bb42cb817e85db188c18285cd1e26170a171c355099e0fec09c859505bf007c877804685bb105416e8bd302d22fd216ec115015e05d41a242db8cba04541c582d986aa1d5c2b382d189be15bc73590fb02d9026e1aa801f0e2a08c404d84dd1ae6011a167caad1e6627fa166cdfb0aae12aa165c23109b10b0e01082970bc10b06118823b024e159c0d581368133150404c424b916e05fc2ed804712fe25d412588f4857b08c409342b384961952158c43f05790abe21d82bc80e701cc15e42a38a0a0af214fc43705790a4621482bc84f713ec15e42758a020af2133c51b098100e62998038848b14d401c423b8a6e00e211bc52f007108b622780388453152c01c421f8a9a00e20d7c1af007106ae0d58038843712f401c410d897e00e2084c10d0211086610d8218843b0114874421984ba08720ecc58b07f106d64bf818ba2da007a0aac57f0c6a076209ec06303c104be28b85ac8217456c00f40ff8756)) (q (ReplayFast.packedGroup 6 0x860028231006a008405281ab011a1a5c114823b21d2073402780cb029d02b60538047000a1044118873121ca00d432f40a7814e151c8ac801f1eb20bb2053c0470b8e00140238847052208d427984ea812745bc00f408383fa091c058897e808f003c023818b121e46a41a54035812602b4002809301061d0401a408381c2024c00b80830b8e030a04cccfd1e023eea049c00f011701b4045804700c600140f08903045644f462a858f07f6045430584dd02de18942a38d0c8117171c041c8b9003e211c0418579000a151c29d81b70579020e45c86528037243c53280971161004e04a823102b50016002806d0026255c04c813d0027001404181d50126006c0098011114a32844dd4013803e456c00940838106024c04589028107029c1158083008d029e0498013014e042c00840a7803631e404980bb1149024e00289330126001405389a5032a03a2053c0050133005c05c40938036001400b80b91121022e00d832511e216a4828401b8036020e2e38843002501a67fa802280272a3400980bb157d004e009806905720012034c01300da001432e8a8d008e03b449d801f0262420a009ca65151a007c0098047162e01a4036893a80d3001405684a28027007c036897f151a001404585790dfa0a2c82a87d9139500160028013151a0d2c64680b880a709d4126401380a6004c03680050f6e02e2009c005002601a44268349228d01a60368053036a048405c4053803e2a3c00983f7228e23c2002c18b06962a3402980990042001418d8093003e29945d2875701061de41978069108d014e0d980a70042156c02987991422272c18680fe80a7007c02985e7228e007c2f380050126276c38a8655035641c408640a7814e01b447f409983aa004a03cc291056101467158d630a3e389a026c4a308b6381c07c80df06120a74120404580be33da01cc21f0071003e009800f008a412402840458606004a007c18b157e003c0098f17022e0e9c62287568027007c02285e70026011c2ba8ed10ca6110c29d82eb067218946e28126808b004c00f8047001e011486a884700da06d40268c8d151a04c460e404d9422003c4588099157e013425782310a8e366403c8524809b1e7c0c680da808b004c0238a11139604141a5401381c2004c022828f003d011600f832501ae0362009c325003e08bc06b81b5001e02cc00f80d9008a08c446b865f009a0ce482083a7230a004c85f875681b32a341fb91971349035e00781b5016604840af40b3816622c2061cc55008d02ce436808510f102b68a081b88143385c0578e18812b00ac1908217042a30a487640838106045412d408388b6007c04184451ca6077404a90268107007c546811514ca476c8c4404d9422162c261879f116208144e583ab218a1d5c0098d99046100d681e8050800b001400780a302fe007c01a8045808a45bc68189ca808b45bc5084035800a0c6c2e78199000a00d402290850a8e001201ac00f2146006c0268225024600d42ce84170142020c0d3803103b20a2c6d840838036003c851804d044a39e401a859d0142088409184171f5201b40e5839f1d5a04ac78081e70de61d5c04187290c6a0d6c1a88847084a0bf40c981730081028600d804d044a048c00790a3006a167420b8e790142028c0bf82211d0d0286007801b009a089409190a3006a167420b81a7014605fc00f80311f52171c42388b9043207bc11140358c4600d2026c06d009a05fc010404d8142401400d90a30cbe104440187930942167402680ad0166006c851879308221674802818702520ec410a838681671d5c15a813f030e095a056c01b200a197c3128d072261028602980a1022a0cbc496897f2102395c1d390590159028600281cb0332007c05084b50a51006e00d8020815b247c1d5892c811b03240d190e8804702342b7401b8036011c00780228037003c05681ab0186189401c823b1c26006c05940c38356148a059d02d039902b60d280fd00a6003c02380d7034a08ac0568a4f065e131419f40ad801e035c06c82930ead029e036892c811b0cdc7ea4053801e014c466890f014e36648ac83a7075617a4462808d108d029e0d5801f014e211c2f78f4720e21952053c00f000a024c2e385e08127192c007828c80a70084228800f074e098432a4045801e23c40368957151a00840bf83f705e60114023822b1e52269418d82a7001e420447840458116003c4788a8d0bd201140bf914707ed0116008911d000b06ac0028093018a033c06880d3003a030c0bf8554800b003c00286210c46186c0c840058042011400280c3047618941cf83a30aee003c25683a704de2832002c021008a05fc0078005007227740e685bf009e0e8c0a78fa9019608b4059404f979a3a641168f671f4100160108045001e189410d83a31d16425c22a885d1d32011c0e680050b3901160bf800f01ba08a401c80c30c4a110c2498497207e007c84b81ad00a50086051800f801e0e9c0ae8020801f00840d584b5009e011c007839d0616471400f400f801e011401081ab0346007402780470516007c2ba80a7052a0aaa050c2ed22b100860278047004202841d0828b003e15d480b80a78baa42b417640a1874e3664010c1cd001e011400e80a7014202b41148021043e098a010c00f008a007405380ad01420082056c1a90072) (ReplayFast.packedGroup 6 0x1362017c02102163acc07e802f00ba16f41488630805f03f42518021021601ac097806d022605348a28275026230b407f84c7027a12cc05a402b9c3a02fc619402781ee004a00cc11f04f60042009c06b012a008401780270032025c046806d019200ac009812902ca028c0a1821302da0fec2c38046814700bc0138019012e06dc0ff84a10bc102560ca8013811a03e40178019004e3ea4064802b02aa00cc12e89a10512063c0998012811b03e4066806b1f7205240ca81b102aa00cc0c6807b0512192c25180a3012a056c10b8237011905260178019004e3ea40a482150739052601780270032025c03580f900da0324015814b03623494144817102fe00cc06c817702ca05240b682670306096c104856f079e1b020a5c06b019a3ee40a5802f00323e840ac85ab0119052e01780270032025c2f084a1173d04a606c8cc281bf05cc006856e814701ac0518fb9038a12ac07a8e070c9605fc0ae808d05023a6406f81b10385037e017801903a6052c11b40a381ba037c05184a302e6063409482c302ad028e7dc848b093e3bd405141c38956381c16a403f826204d409f400d801a00fa0e0c00d059906fe00681c083730034167400584160012026c00d009906de2118004836b0adc00241b3801a07aa0d8c00d043106b637b800480f701ec002406f801a01ba0d4c00d13f5069e0068fd2834b00342ab4199801a1b6a0cbcaf300090076006801c832b00346fd4193a38e00120c8cfc50009055e0ab8004831b43d4002418b9d9200120c3c50f000905fe321800482e7196400241718c7e00120afc63d0009057631c800482ab18cc0024151801a27e20a7c00d140d053600683f6828300344ec413f801a275a09ec00d10ed04be0068a02825700344fb4129801a0f0a093c00d0fe9048e00687fa823300343f94117801a24a2089c00d1255043600687f6821700345044109801a2612081c64500090406323800481ff003446540fd801a27f2078c641000903a6286800481c7142400240e1801a280202cc059111d036e0d9805881b30e4400240d7801a155c0d840c380b2215205dc23902620faa05cc1fb08bd02ce37988b3000a18f42ca819681633c040648e94815b09cc00140979f520a5c1ce409181ba033406f848f012d021600284f30c8a038c5f980af1b1901762a98d40803f0014006813d0b92007c284823500ba24ac494803b124d0176002813d0a1219642e490f500ba031c2b58c0480bb0504002801f027a142432c915900ba08c402d813709ae05c411d405d800a14241c884d10c3a135c11a901b000a1e3415e401f800a128c284801f000a128c2848ebb0722172c268861d09ae39241fd9031001a008402e808512520eac32b8d990a760af2042d0e722c625c202ec91d22c6246202dc9d50009016600280590b96172402d89a3133e00ec4ce405b800a016403685cb0b92017402d8a7f001a04141fb405b801a001402c806d0b92016c02ec00d07ee244c4aa8d4d12a1016e04283f680b3001403680590cb2172c2e4805b12aa29fc5429145012223bc0768a4c80b70034002837b00b201b475d81470b92172c1fb805b002e253c01d895080b7206401d881a80b300341fb80110402097c008403386f6001200bc11903fa337a006c00d00b60012006c05d00b2004405c80170066003402c83c50022048443940a79b6a36cc0578bfc814b13cc12640998262439a045c1310f7900ce019805d094501de04c8077187100ce002808b000a196c01981c4813f0a445ce400d800a0034279806d00ba3c0c0f0405d80ba0012045c0590116003202ec03300b9024e2798e8e811704042894059800a01641aa82d3029901ae2e5800480b300140068059050a19141ed4059800a0034322808b0a1a0d5402c816f1d6613740818625022632940028355001a1434279839f074e027a02cc005001a01ac045850d01e2114c002800d0cb619141eb80050cb60034322904b01161724035850d0d92172c226809306020c1c1aa83bb00b239d404bcef305790166002800d0c8a1724045806b0a1a1b2432d904b0b96113404983bb055a025c1d38301060e3db4218835509e617c47798109013e30c402c80a521da0c7a052c0af223d027e2a3855f106641044184097829a0012049c26507a502368bb84a28117001432d835501130714251404f809e0842041c7b904561f9a02cc00517920b4c69980af1a6a172430740519d660cea027c31f015e0142023c83b22da20e201ac23d053e1d1a010c5c90009007e00f82310b960e2200dc0050cb2142400d84d70462398400f401b800a196446b806d0036001432c850911aa0164165801f800a196486680228037001432c85090c3a23541c4400f8522151c20a4005801e01b401a801b0042276c50888cd008e0014208892d012608c40b78251003e045464085e70bb20cba010c01f003600d4466804f10f2116c38a8020809f00d45088097000a417c23083fb0886013c0498230809f001426e811503860664049823a803702b40238005014e08c400d88e31292299404291472102265c0aa86510b6d006e04680ad008e00140538231009e020c00d809701160222046c04f109a396c4584083808e00140538231010622dc487808b810a23140aa88428107022c00280a7046211941fd84d70106027a027c0a7015a))) (q (q (ReplayFast.packedGroup 6 0x2f0c02c80af003232aa007cbaf084a003c13f800f04d209e4610801100060b2461d8c3909120d045f480ef03b60e543078040801f00440028341001e0a145fe8c39187603c413684890006019410782d704a61ae45f481db0736039c5d384a3003311dc09d400f8022001400481670682003c61d8e031c6e36ec0c281891a7633fc1b586991da60d640564015802205547f5400f80d6002400280e90472006402983ea80130044007858b00da432c004400f80d6003c38782a10021003e00f801102aa01b418e80270056002400a80250052031406780d101a60d9c882890b001d00ae0028513002201b4092808f0011009e008806d1b0a002200fc01100da1e0c0044011800a057c00880270042007c0c3818100d63acc02890f7021e3a6c09c402780220584016816301ba001473280f1216a418c00f842d1d6643340fb80e30072342c7ae804e803f004400281851e85004603580270022008400284f3003e00d4018824d005635345584035803e00142798541013e00d479989bc803f00142798f03006a04aa008c01f004e00448998004803f0084013800500da03a400f817d094603c40258047037246a401b40478096011c7998d4d1065012e3f587e9222e1f92023c10d0246445c08c401f800a03a4013801f069a39ac0b785f1008e151c6c94047800a03a400f834d004e39ac0b785f1008e151c69c4047804e0014074801f1cd60d340b785f102d2151c67e403d9a6a363c0b48cf8803f0014010860f00da03a465288b3004e3acc79181c10bfe16f400f86650ca201da01bc0ed0f8100d60528004805709344d940278042183c002818701c601b401380470ab600ac01a803d02fa051461980371b1e1bec09080da807b01b400280e3004e03ea01ac047004e0014071818700da051469a402b800a061c071806d004e011c01a8145004e001407181870ab634d488380711c3232b40ca803d0056363c0b481bb03ae1ea409a84d2808f01b400280e3030e009c0a3803519ea06942198046806b183c0368005030e038c0138035028e011e6668cf90ace13a467e403580fa0eac0cc81bf02360532013c00501c6009c035841900da061c0438156804f0084307806b000a009c071818702e6159c01a8ca5008e03b404e802e808f00140c38027006a329403580471076049c72d87be808f00140c3806d004e00d4652817d01c6011c3dc80750fc1011e0028027006a32942b38005030e01b40be80e3005e391c0454035800a0084013806b0ace00bc01a800501c6109405d8664806b00140c380e300da468408a817302fa02740768057014e0684041402f9a6638742748e22804f00140c3910701c601b40558005030e3f8200fc0a1185d006617085e91d99003653085ef14b90016010806d000a01ec75984a32196183c2de81b5005e003400f8291003238ac8558547004d007e017801f0019009e0138091095500be002807b1d6616f4261802f04ea0672017c02f0042183c002807b156e0a4400c8e28805f001403d8eb30b7a01ac010802f0986458c00c8e330a8200c61268aac805f458c006c00500f63acc2de800d00320674008400d8042001403d84a3219601b40da8eb30b7a42ac01384ab092202442a38e331c6e09ec1704005800a00840068eb30b7a00bc0a8827b0339007e010860f008d00360178005003e00840068e31029d00be8b1801e801b14ec02d4005805e070402d81f3001a2d54002400d805e06540d281c100b600c4772918302e6040430e806b094e00d426b861f03e6035c0108f8b01da183c00f800d1f66396c1ff80590522212a006c02f032a069413f81c100b600c48c1817302021874253803509ae03b40108f8b001a0ba40d3860f00d60084001805900961c746db87b3195d016671680bb1c39012e14f84e51a6500c60178195034a07040b981010c3a129c034803509ae016c00682e901a2187c0f980d700423e2c30d80ed034e183c00f83190476418c0d7815708ee001413f8c41006201fc02580210c1e01b472d812d0f420bd44848cfe800b00bc0ca81a50382129c0b980ed003e01ac89b82571cb6001201ac473027500be02c80f7010239d424784a70042183c0178035012a11cc0ac40959c2e37f41e38d8c81030084307802f047a1d1c02d827b09c20a440d9865680b3016440e812900b63aca02cc02f0e8e01648a990b500b60f3a02cc7470042183c11e82af09ca34c45e0402f85de182400fc01f038200bc040805900320eac70d408180b201ac01089bf138602644d14059803e3acc0e0802f0042017456b8081138601644dc40819d6616f41d5819a80b309ec023c2911c51007e010806d02e6040430e801f12ee270c1868d9d0042007c4e1806d12ee01ac5618a85023e430c0988e21185a045420c847503a222aa00fc2910042183c00f804702e6040430f802f1c52047c1498059103e062c1d58e1903e6035a023c9a30522047c714401f82e6040430e80210c1e00bc03584d709b215bc19b8115003e26fc0638c550522230c71482930fd6064c40e8c63010209fc14282bb09f208f200fc29102e6040430e84d70042183c6c78e29003e059c0bd8e6b1865007e0b981010c3a01b4023817d0326007a023c17302021874023402f804201b40858109022600bc0b981010c1e18741488e29023e02360a680479ffe) (ReplayFast.packedGroup 6 0xcdc25384732009006e0368005001a004406580c9019a016c7ea823109ae080c07a81ab0399004e000800d0596137c26c801b01920334009838309463f5402d401b801a136425c84df00d6005400d801f038a015200fc015001a15bc00684d90c4a0b2c00a8c470045006e00684df000a009400d824f00da00a400684df07f6008402e806b0002001400a82d1003d00a60068005002a04dc2b74025801a136425d82cb004a009e75990ec804b0014006800322a600040b684df07f6008402e806b002a128c076824f003f081c5da8c83055e1d7a00bc003002e17bc2f489c6802f01b400f80170bd2044a00fc01700da00140be83ab02a60a4c14884ee803301ac4b840178bea17a42fb8025003e0eac00b80650032406200fc01f1ab60034257808d003e17a409880290546009a014c4cd023a009e0028122804b391c00fc5e9003e01ac0974019879600641e4401f861a17a4035800507563a8c41d401983ae044200bc30d1d2500061438000802b05fc000401182e20002007c27d00010036081800080130a0c000400784e20002002c0d90001000e0198001802200240d68005030e01b4010806b003e00340008419000e000c6bf8431001e00540988e1d002e08cc4704017800a0084279806d18aa01e44a34015801e00240088021000a06b40368187000e000c6bf843100d6000420c800d14aa04fc52b88df0bd20a441798015018201bc6ff400f800a001c00f84f3026a1332003c01f00220014004806b035a00040368187000e024c0024007813a04c409a91b080070024008806b035a000420c801f004233dc09881351426295c2f4827719fd0006010842500da00140048187002206b4010806b003e005c0128147000e000c134826d19e233a400c860f000201141528473001d009639080990d15006630784750089000e00b800700da00140048187002206b40a3800d02aa0c74035802100062f3c14480e101e610cc1278018800700440018017000e01b40028009030e06b40a3800d0042009414480e1035210cc013884519fd009e03680050012061c00881ad028e01ac010834110ea0b5c0228001177233a47ae80e51f9e065c07d4025802e001c03680050012061c00881ad028e00340aa831d00d6008485480491cce006602288750181001e03680050012061c00881ad028e00340109107050a09fc1398003000e1e8443a8588802f00440048005030e005c1398019004a3dd40c84025800a061c88380b1175a073a00bc01f002e04c41fd806b0042109411c8c3b0c1e02da00bc011001a007c0028009030e055418e84f3227e0c6c0d59096801f002400f80110042005c002860f004a06b4035854508b601b40c3814719ee33e40338e6b1772159c631800f093e128467e8cdf0992000424281db04823bbc65282c51f9617fc649402580da00140c38011035a051c03581310e42017c883828504fe09cc0038002802f01b40028009030e00440d68147003e01ac012809d026204d401f8885002e2512012c0050012004403581ad083201b40c38147004233dc43a8e25033e051470e400d803e00240b9806b004200142798425004a009c098802901da37b400685e9066900a600881ad02e638940768418804f00240b980110042109400f806b035a00140c3806d047203b420c8e25013a04d408e8a5519fe0a4406a4025802206b40b9806d0ad603b420c8e2502620fca00fc011001201ac01081ad00da007c4a7895500760b9a00fc01f001205cc0088021035a01ac21283eb01da106471280250c0629fa012c42f0076089a00fc011001206b40a68021000a061c00f881b103e0a6c3de401f802200240d680db00d6008400f802511d623a401d88ee804b0044004806b004206b400a802900e60094013860f22d60112013c01100d600840d68005030e055403680b8804b002400a8029005600440358021035a009413680e100de000c219802719d233fc67c822b0b4629f2015c011000a061c0aa831d00d6008403680572152183c02240258042009c0128000804f004400281550636078c0d681870ab601b40a380b31042159c04d802e802b00140c39107050a09fc1398003002a02c4003401f802200240d6806b004200140c380270056441c142827f0152007c11f8a7f084223ba00fc115002206b406d814d004200140c3801f02d200b41798d291bfe2eb40e483a8805b045400881ad000a061c03687a111d607241488bad007900ae0048011004206b401488eb0c1e0a446194029801200a400881ad029a01ac01082f3184209e413680e100de2ff42198041045629f2014c01100d600840d6806d047e29fc4778c33045610c40248bfc804f004401081ad029a01ac00284f302ea05ac00f823f150a29fc2d284f10795007e0108011035a0534002818702aa091c47581bd191500660f8801080130084004400780220d046788001000e33a2007c071000a20d407584750109002600f80050012003c07881670c1e128c7918eb30b7a17fc01380b700560064014402b808601840388005009a3f0c3378085005634d47158dff03ca02f2015c0af1c4613a46994029995602bc6564027800a03c4013401f800a03c400f802785a604ea012cce9054a33c200fc00500123c8c2ff84a308b6183c0c0800f00e201ac07880e9010a0114705866d0cee)) (q (ReplayFast.packedGroup 4 0x3e00481050001002e005899e801b002c53e4009801605340038001004200145d2810c800f002c0358003000200548b18007137e268c2b98131218e392c4ca80ed1185001e8b1801500d600040038009025e391c07680fe800f002c000800722c601ac0068ba514fd003600591630ae600240a690c70281002600b8c04800f458c0358003000a000400d87ea80030084003800b000200140be82a322c62552003c00b00020b9c00282a302f90006010806b000600740008917003235344b740018042000c00380010022004a003c00b002a04c41bb81c701850006005800f000e0024000806b003a0054006801f0832071c37f80c2803f38246248ddf1b7e0bcc164820f17e21abc77390e704a9007603181e102e6044c006802102f2045a00dc83b020a048a009c977002e1952008c0c70756044a005c01d0026006c00f80230946002c0838026801700540768013000a01b400f86c90016189484b400b801a01b40098005003e008403580110015008e0368013000a007c010806b001a0044118800b9ab2002a00fc01b002a022200dc013001a00140019153001e001c03580150036135c312801f200a07e42c282970532178415580df188e068c0fa401f803601b400684d704621894002801500b601a409b839e80370034009801b002a) (ReplayFast.packedGroup 1 0x1b40358021000a001c00680090002000c082800a800b000c0028001000e003c41b919d1379003e0028001000e04c4007833d0fd1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29323 : (runProg 6 (evenMask 217) (s29323,get4 s29323 0) p29323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s29323 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4839 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,(R Z5639 u117 117),Z774,Z774⟩,⟨Z1723,Z6798,Z1723,Z1723⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7693 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z5000 u60 60) u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1013 84),(R Z5777 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),(R Z6922 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3382⟩,⟨⟨(R u1 Z396 1),(R Z5295 u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),Z6074,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2253,Z7141,Z2253,Z2253⟩,Z3983⟩,⟨⟨Z576,Z5435,Z576,Z576⟩,⟨Z1432,Z6586,Z1432,Z1432⟩,⟨(R u121 Z2541 121),(R Z7416 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4666 u60 60)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4866 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z5669 u100 100) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),(R Z6829 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2961 121),(R Z7744 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,(R Z5038 u117 117),Z287,Z287⟩,⟨Z1079,(R Z5828 u117 117),Z1079,Z1079⟩,⟨(R u104 Z2071 104),Z6968,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3446⟩,⟨⟨Z459,(R Z5340 u100 100),Z459,Z459⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6190,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2313,Z7219,Z2313,Z2313⟩,Z4082⟩,⟨⟨Z626,(R Z5469 u117 117),Z626,Z626⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6716 u80 80),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2626,(R Z7470 u80 80),Z2626,Z2626⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4898 u117 117) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),(R (R Z5699 u100 100) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),Z6850,(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,⟨(R u116 Z3114 116),Z7791,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5218 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),(R Z5853 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2131 u107 107),Z7018,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3519⟩,⟨⟨Z486,Z5363,Z486,Z486⟩,⟨Z1341,Z6370,Z1341,Z1341⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7261,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,(R Z4248 u60 60)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5497 u60 60),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1591 93),(R Z6749 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2659,Z7543,Z2659,Z2659⟩,Z4779⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4954 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5747 u117 117) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6888,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3317⟩,⟨⟨(R u71 Z333 71),Z5263,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),Z5986,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2194 43),(R Z7074 u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3663⟩,⟨⟨(R Z543 u107 107),(R Z5394 u120 120),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1389,Z6478,Z1389,Z1389⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7354 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4473 u100 100)⟩,⟨⟨(R u7 Z720 7),Z5611,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z6779 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7609,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4846 u100 100) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z780,(R Z5644 u120 120),Z780,Z780⟩,⟨Z1734,Z6807,Z1734,Z1734⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),Z7708,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5013,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5783 u117 117) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1997 7),(R Z6932 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3388⟩,⟨⟨(R u65 Z421 65),(R Z5304 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u120 120),Z6102,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2280,Z7154,Z2280,Z2280⟩,Z4010⟩,⟨⟨Z587,(R Z5448 u100 100),Z587,Z587⟩,⟨Z1436,Z6626,Z1436,Z1436⟩,⟨(R Z2556 u117 117),(R Z7440 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4688 u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4880 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,(R (R Z5684 u100 100) u120 120),Z873,Z873⟩,⟨(R u43 Z1773 43),Z6833,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7750 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z291,(R Z5045 u60 60),Z291,Z291⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5833 u60 60) u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6989,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,Z3470⟩,⟨⟨Z472,Z5347,Z472,Z472⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6222,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7238 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4190⟩,⟨⟨Z632,Z5482,Z632,Z632⟩,⟨Z1559,Z6723,Z1559,Z1559⟩,⟨(R u116 Z2640 116),(R Z7491 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4927,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z5709,Z909,Z909⟩,⟨Z1894,Z6859,Z1894,Z1894⟩,⟨(R u126 Z3200 126),Z7802,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z320 71),Z5239,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z5860 u60 60) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7031,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3545⟩,⟨⟨Z490,(R Z5371 u60 60),Z490,Z490⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z6390,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z7269,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z4291⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5504 u60 60) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6754 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7578 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4961,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5762,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u104 Z1953 104),Z6892,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3326⟩,⟨⟨(R u7 Z337 7),Z5271,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z6002,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2207 43),(R Z7085 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3756⟩,⟨⟨Z547,(R Z5399 u117 117),Z547,Z547⟩,⟨Z1393,Z6502,Z1393,Z1393⟩,⟨Z2486,Z7370,Z2486,Z2486⟩,(R Z4494 u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z5615 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R (R Z6783 u28 28) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2830 63),Z7636,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4853,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z5650 u60 60) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z6811,Z1755,Z1755⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z7715,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5019 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1047 u29 29),Z5818,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6938 u80 80),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3422⟩,⟨⟨(R u65 Z428 65),(R Z5315 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z6130 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7194 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z4030⟩,⟨⟨(R Z595 u80 80),(R (R Z5452 u60 60) u100 100),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u84 Z1440 84),Z6662,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7449 u28 28) u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4713 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4885 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R (R Z5689 u100 100) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6840 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z3046 121),(R Z7756 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z295,(R (R Z5054 u60 60) u120 120),Z295,Z295⟩,⟨Z1106,(R Z5840 u120 120),Z1106,Z1106⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6998 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3489⟩,⟨⟨Z478,(R Z5353 u100 100),Z478,Z478⟩,⟨Z1317,(R Z6306 u80 80),Z1317,Z1317⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7248 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z4206 u100 100)⟩,⟨⟨Z647,(R Z5486 u60 60),Z647,Z647⟩,⟨(R u63 Z1571 63),Z6728,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u116 Z2646 116),Z7518,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4939,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R Z5730 u60 60),Z935,Z935⟩,⟨Z1908,Z6866,Z1908,Z1908⟩,⟨(R u63 Z3231 63),Z7831,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5248 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5869 u60 60) u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z7046,Z2166,Z2166⟩,Z3613⟩,⟨⟨Z499,Z5377,Z499,Z499⟩,⟨Z1374,Z6414,Z1374,Z1374⟩,⟨(R Z2449 u107 107),Z7275,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4306 u60 60)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5594 u100 100) u117 117),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1641,Z6760,Z1641,Z1641⟩,⟨Z2735,(R Z7590 u28 28),Z2735,Z2735⟩,Z4791⟩⟩,⟨⟨⟨Z141,Z4983,Z141,Z141⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5766 u60 60),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1960,Z6897,Z1960,Z1960⟩,Z3355⟩,⟨⟨(R u71 Z361 71),(R Z5275 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,Z6026,Z1191,Z1191⟩,⟨(R (R (R u43 Z2214 43) u59 59) u171 171),(R Z7118 u28 28),(R (R (R u43 Z2214 43) u59 59) u171 171),(R (R (R u43 Z2214 43) u59 59) u171 171)⟩,Z3868⟩,⟨⟨Z553,(R Z5405 u120 120),Z553,Z553⟩,⟨Z1424,Z6530,Z1424,Z1424⟩,⟨Z2507,(R Z7400 u80 80),Z2507,Z2507⟩,(R Z4539 u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5628 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z6787 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2839 63),(R Z7645 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z5665 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u100 100),(R Z6819 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2953 121),(R Z7734 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,(R Z5032 u117 117),Z268,Z268⟩,⟨(R u93 Z1060 93),Z5823,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),Z6952,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3428⟩,⟨⟨Z452,Z5322,Z452,Z452⟩,⟨(R u121 Z1271 121),Z6158,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2294 u100 100),Z7207,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z4058⟩,⟨⟨Z599,Z5465,Z599,Z599⟩,⟨(R u93 Z1487 93),Z6706,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u116 Z2599 116),(R Z7461 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R (R Z4721 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4890 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),(R (R Z5694 u100 100) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,(R Z6845 u28 28),Z1822,Z1822⟩,⟨(R u116 Z3102 116),Z7769,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5210 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R Z5845 u60 60),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z7009,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3501⟩,⟨⟨Z482,(R Z5358 u100 100),Z482,Z482⟩,⟨(R Z1337 u94 94),Z6350,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2347 u125 125),(R Z7254 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z4239 u117 117)⟩,⟨⟨Z657,(R Z5491 u120 120),Z657,Z657⟩,⟨(R u93 Z1581 93),(R Z6738 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2652,(R Z7528 u28 28),Z2652,Z2652⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4946,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R Z5741 u60 60),Z943,Z943⟩,⟨(R Z1923 u117 117),Z6884,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z5254 u100 100) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5970 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u110 110),Z7061,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3642⟩,⟨⟨Z522,Z5390,Z522,Z522⟩,⟨Z1384,Z6438,Z1384,Z1384⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7297 u28 28) u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4455 u117 117)⟩,⟨⟨(R u7 Z713 7),(R Z5605 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6769 u28 28),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7596 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4795 u117 117)⟩⟩,⟨⟨⟨Z163,(R Z4989 u60 60),Z163,Z163⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5771 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1969,Z6909,Z1969,Z1969⟩,Z3375⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5289 u120 120),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1203 u20 20),Z6058,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2246 43),(R Z7130 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3935⟩,⟨⟨Z561,(R Z5410 u60 60),Z561,Z561⟩,⟨(R u84 Z1428 84),(R Z6554 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2518 57),(R Z7407 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4623⟩,⟨⟨Z761,Z5633,Z761,Z761⟩,⟨Z1706,Z6794,Z1706,Z1706⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7660,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4834 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4842 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,(R Z5640 u120 120),Z776,Z776⟩,⟨Z1724,Z6799,Z1724,Z1724⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z7696 u28 28),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z189 u100 100),Z5002,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5779 u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1993 7),Z6925,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R Z5296 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),Z6086,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2255,Z7145,Z2255,Z2255⟩,Z3986⟩,⟨⟨Z580,(R Z5439 u117 117),Z580,Z580⟩,⟨Z1433,Z6602,Z1433,Z1433⟩,⟨(R u121 Z2542 121),(R Z7420 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R (R Z5670 u60 60) u100 100),Z859,Z859⟩,⟨(R u43 Z1767 43),Z6830,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u121 Z2962 121),(R Z7745 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z288,(R Z5039 u120 120),Z288,Z288⟩,⟨Z1082,(R Z5829 u120 120),Z1082,Z1082⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u120 120),Z6976,(R (R u104 (R Z2077 u100 100) 104) u120 120),(R (R u104 (R Z2077 u100 100) 104) u120 120)⟩,Z3447⟩,⟨⟨Z462,Z5342,Z462,Z462⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6194 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7220,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u93 Z628 93),(R Z5470 u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6718,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2632,(R Z7471 u80 80),Z2632,Z2632⟩,Z4736⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4899 u60 60) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,Z6852,Z1871,Z1871⟩,⟨(R u116 Z3115 116),Z7797,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5219 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R Z5854 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,Z7019,Z2136,Z2136⟩,Z3521⟩,⟨⟨Z487,Z5365,Z487,Z487⟩,⟨Z1358,Z6374,Z1358,Z1358⟩,⟨(R u63 Z2409 63),Z7262,(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R Z4266 u100 100)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5500 u120 120),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1604 u127 127),Z6750,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2665,Z7548,Z2665,Z2665⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4956,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R (R Z5748 u60 60) u117 117),Z958,Z958⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6889,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3318⟩,⟨⟨Z334,(R Z5266 u60 60),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5990 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2196 43),(R Z7075 u80 80),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3665⟩,⟨⟨(R Z544 u107 107),(R Z5395 u60 60),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1390,Z6482,Z1390,Z1390⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7355 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u7 Z722 7),Z5612,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),(R Z6780 u80 80),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2825,Z7614,Z2825,Z2825⟩,Z4805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4847 u60 60) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z783,(R Z5645 u60 60),Z783,Z783⟩,⟨Z1743,(R Z6808 u28 28),Z1743,Z1743⟩,⟨(R u57 Z2945 57),Z7709,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5015,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z5784 u60 60) u117 117),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6933 u80 80),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3390⟩,⟨⟨(R u65 Z422 65),(R (R Z5307 u117 117) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z6114,Z1235,Z1235⟩,⟨Z2281,Z7155,Z2281,Z2281⟩,Z4022⟩,⟨⟨Z588,(R Z5449 u100 100),Z588,Z588⟩,⟨(R u84 Z1437 84),Z6638,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2560,(R Z7441 u80 80),Z2560,Z2560⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4881 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R (R Z5685 u60 60) u100 100),Z882,Z882⟩,⟨Z1788,Z6835,Z1788,Z1788⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7751 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z292,(R Z5048 u120 120),Z292,Z292⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5835 u60 60) u120 120),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),(R Z6993 u28 28),(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,Z3471⟩,⟨⟨Z473,(R Z5349 u120 120),Z473,Z473⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6266,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2334,Z7240,Z2334,Z2334⟩,Z4191⟩,⟨⟨(R u93 Z635 93),Z5483,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u63 Z1560 63),Z6724,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u116 Z2642 116),Z7494,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4743⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4932,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z915,Z5712,Z915,Z915⟩,⟨Z1897,Z6860,Z1897,Z1897⟩,⟨(R u126 Z3201 126),Z7804,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5244 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R (R Z5863 u117 117) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7038 u80 80),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3546⟩,⟨⟨Z491,Z5374,Z491,Z491⟩,⟨Z1370,Z6398,Z1370,Z1370⟩,⟨Z2429,Z7271,Z2429,Z2429⟩,Z4296⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5506 u60 60) u120 120),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6755,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7581,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4963 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),Z5763,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1954 104),Z6893,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3351⟩,⟨⟨(R u7 Z339 7),Z5272,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z6006,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z7097 u28 28),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3823⟩,⟨⟨Z548,(R Z5400 u120 120),Z548,Z548⟩,⟨Z1421,Z6506,Z1421,Z1421⟩,⟨(R u104 Z2488 104),Z7379,(R u104 Z2488 104),(R u104 Z2488 104)⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R u71 Z745 71),Z5625,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z6784 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2832,Z7639,Z2832,Z2832⟩,(R Z4810 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4857 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z5658 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,Z6812,Z1756,Z1756⟩,⟨(R u121 Z2949 121),Z7727,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5029,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u29 29),(R Z5819 u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2016 71),(R Z6939 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3424⟩,⟨⟨(R u65 Z431 65),Z5317,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z6134,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z7195 u80 80),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,(R Z4038 u120 120)⟩,⟨⟨Z596,Z5456,Z596,Z596⟩,⟨Z1443,Z6670,Z1443,Z1443⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7450 u28 28) u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4714 u60 60) u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4886 u120 120),Z35,Z35⟩,⟨(R u84 Z892 84),(R (R Z5690 u100 100) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6841 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z3048 121),(R Z7763 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z296,(R Z5196 u100 100),Z296,Z296⟩,⟨Z1108,(R Z5841 u60 60),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z7000 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3491⟩,⟨⟨Z479,(R Z5355 u100 100),Z479,Z479⟩,⟨Z1322,(R (R Z6310 u28 28) u80 80),Z1322,Z1322⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7249 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4216⟩,⟨⟨Z652,Z5488,Z652,Z652⟩,⟨(R u63 Z1572 63),Z6731,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u116 Z2647 116),(R Z7523 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4748 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4940 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R Z5736 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1919,Z6870,Z1919,Z1919⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z7837,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5250 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z5954,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z7049,Z2171,Z2171⟩,Z3633⟩,⟨⟨(R u43 Z503 43),(R Z5378 u117 117),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1375,Z6418,Z1375,Z1375⟩,⟨(R (R Z2450 u107 107) u127 127),Z7277,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R Z4308 u60 60)⟩,⟨⟨Z705,(R (R Z5595 u100 100) u120 120),Z705,Z705⟩,⟨(R (R Z1653 u80 80) u94 94),Z6761,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7591 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4792⟩⟩,⟨⟨⟨Z156,Z4984,Z156,Z156⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5768,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u104 Z1962 104),Z6898,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3357⟩,⟨⟨(R u71 Z363 71),Z5285,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z6030,Z1197,Z1197⟩,⟨Z2242,Z7124,Z2242,Z2242⟩,Z3895⟩,⟨⟨Z555,(R Z5406 u60 60),Z555,Z555⟩,⟨(R u84 Z1425 84),(R Z6538 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2509 57),(R Z7402 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4543 u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z5629 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z6789 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2840 63),(R Z7648 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5666 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u100 100),Z6822,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7737 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,(R Z5033 u120 120),Z269,Z269⟩,⟨(R Z1072 u117 117),(R Z5824 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),Z6955,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3441⟩,⟨⟨Z453,(R Z5323 u117 117),Z453,Z453⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6174 u80 80),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2295,Z7208,Z2295,Z2295⟩,Z4071⟩,⟨⟨(R Z620 u29 29),Z5466,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1490 93),Z6713,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u116 Z2602 116),(R Z7464 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4722 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4891 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R (R Z5695 u100 100) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,(R Z6847 u28 28),Z1827,Z1827⟩,⟨Z3103,Z7772,Z3103,Z3103⟩⟩,⟨⟨(R u7 Z309 7),Z5212,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),(R (R Z5847 u117 117) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z7012,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3503⟩,⟨⟨Z483,(R (R Z5359 u100 100) u117 117),Z483,Z483⟩,⟨Z1338,Z6358,Z1338,Z1338⟩,⟨Z2401,(R Z7256 u28 28),Z2401,Z2401⟩,(R Z4240 u117 117)⟩,⟨⟨Z663,(R Z5492 u60 60),Z663,Z663⟩,⟨(R u93 Z1582 93),Z6741,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2655,(R Z7530 u28 28),Z2655,Z2655⟩,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4947,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),(R Z5743 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1924,Z6885,Z1924,Z1924⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5255 u100 100) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5974,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,Z7064,Z2186,Z2186⟩,Z3645⟩,⟨⟨Z525,Z5391,Z525,Z525⟩,⟨Z1385,Z6446,Z1385,Z1385⟩,⟨Z2454,(R Z7300 u80 80),Z2454,Z2454⟩,(R Z4456 u117 117)⟩,⟨⟨(R u7 Z714 7),(R Z5606 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6772,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2815 126),Z7601,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4992 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5772 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u110 110),Z6910,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3376⟩,⟨⟨Z387,(R Z5290 u60 60),Z387,Z387⟩,⟨(R Z1205 u20 20),(R Z6062 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2247 43),(R Z7133 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3967 u60 60)⟩,⟨⟨Z564,(R (R Z5412 u117 117) u120 120),Z564,Z564⟩,⟨(R u84 Z1429 84),(R Z6558 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2524 57),(R Z7412 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4641 u60 60)⟩,⟨⟨Z764,(R Z5634 u117 117),Z764,Z764⟩,⟨Z1712,Z6795,Z1712,Z1712⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7663,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4835 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4843 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,(R Z5641 u60 60),Z777,Z777⟩,⟨Z1726,Z6802,Z1726,Z1726⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7701,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5006,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5780 u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1995 7),Z6926,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3385⟩,⟨⟨(R u65 Z415 65),(R Z5301 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z6090,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2257,Z7148,Z2257,Z2257⟩,(R Z4002 u100 100)⟩,⟨⟨Z581,(R Z5440 u120 120),Z581,Z581⟩,⟨(R u84 Z1434 84),Z6614,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2547 121),(R Z7427 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5680 u100 100),Z864,Z864⟩,⟨(R u43 Z1770 43),Z6831,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u121 Z2963 121),(R Z7747 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,(R Z5040 u60 60),Z289,Z289⟩,⟨Z1088,(R Z5830 u60 60),Z1088,Z1088⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6978,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3449⟩,⟨⟨Z469,Z5344,Z469,Z469⟩,⟨Z1288,Z6202,Z1288,Z1288⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7223,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4111 u120 120)⟩,⟨⟨Z629,(R Z5471 u60 60),Z629,Z629⟩,⟨(R (R u93 Z1499 93) u125 125),Z6720,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),(R Z7473 u80 80),(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,Z4738⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4901 u60 60) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R (R (R Z5703 u60 60) u100 100) u117 117),Z907,Z907⟩,⟨Z1879,Z6856,Z1879,Z1879⟩,⟨(R u116 Z3117 116),Z7799,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5220 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5857 u117 117) u120 120),Z1129,Z1129⟩,⟨Z2151,Z7024,Z2151,Z2151⟩,Z3524⟩,⟨⟨Z488,Z5367,Z488,Z488⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z6378,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u63 Z2411 63),Z7265,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z4271⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5501 u60 60),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z6751,Z1606,Z1606⟩,⟨(R u116 Z2694 116),Z7561,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4958,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R (R Z5750 u60 60) u120 120),Z969,Z969⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6890,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3319⟩,⟨⟨(R u7 Z335 7),Z5269,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z5994,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2198 43),(R Z7078 u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3666⟩,⟨⟨(R Z545 u107 107),Z5397,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,(R Z6494 u28 28),Z1391,Z1391⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7358 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z5613 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z6781 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2826,Z7615,Z2826,Z2826⟩,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4849,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z784,(R (R Z5647 u117 117) u120 120),Z784,Z784⟩,⟨Z1744,Z6809,Z1744,Z1744⟩,⟨(R u57 Z2946 57),Z7712,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5016,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z5786 u60 60) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6935 u80 80),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3413⟩,⟨⟨(R u65 Z424 65),(R (R Z5308 u60 60) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z6118,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2284,Z7167,Z2284,Z2284⟩,Z4026⟩,⟨⟨(R Z593 u80 80),(R (R Z5450 u100 100) u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1438 84),Z6642,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7445 u28 28) u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,(R Z5687 u100 100),Z884,Z884⟩,⟨(R (R Z1813 u100 100) u107 107),Z6836,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z293,(R (R Z5051 u117 117) u120 120),Z293,Z293⟩,⟨Z1103,Z5838,Z1103,Z1103⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),(R Z6994 u28 28),(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,Z3472⟩,⟨⟨Z476,(R Z5350 u60 60),Z476,Z476⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6294 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2336,Z7241,Z2336,Z2336⟩,Z4194⟩,⟨⟨(R u93 Z641 93),(R Z5484 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u63 Z1562 63),Z6725,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2644 116),Z7505,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4935 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R Z5714 u120 120),Z917,Z917⟩,⟨Z1899,Z6863,Z1899,Z1899⟩,⟨(R u126 Z3204 126),Z7812,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5245 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R Z5864 u60 60) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7043 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3550⟩,⟨⟨Z492,Z5375,Z492,Z492⟩,⟨Z1372,Z6406,Z1372,Z1372⟩,⟨Z2431,Z7272,Z2431,Z2431⟩,(R Z4299 u117 117)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5588 u100 100),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6756,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z7588 u28 28),(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4964 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5764 u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1956,Z6894,Z1956,Z1956⟩,Z3352⟩,⟨⟨(R u7 Z340 7),(R Z5273 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z6014,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z7100,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3854⟩,⟨⟨Z550,(R Z5401 u60 60),Z550,Z550⟩,⟨(R u84 Z1422 84),Z6518,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2497 104),(R Z7398 u80 80),(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R (R Z4502 u100 100) u120 120)⟩,⟨⟨(R u71 Z746 71),Z5626,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z6785 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2833 63),Z7640,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4826 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R Z5660 u100 100) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z6814,Z1757,Z1757⟩,⟨(R u121 Z2951 121),Z7729,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,Z5030,Z247,Z247⟩,⟨(R u93 Z1051 93),(R Z5820 u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2018 71),(R Z6942 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3425⟩,⟨⟨Z440,Z5319,Z440,Z440⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6138,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z7198 u80 80),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,(R Z4042 u60 60)⟩,⟨⟨(R Z597 u80 80),(R Z5461 u120 120),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u93 Z1484 93),Z6690,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u116 Z2589 116),(R (R Z7452 u28 28) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4715 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4887 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R (R Z5691 u60 60) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),(R Z6842 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z3059 121),(R Z7765 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z297,Z5198,Z297,Z297⟩,⟨Z1114,(R Z5843 u117 117),Z1114,Z1114⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7003,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3498⟩,⟨⟨Z480,(R Z5356 u100 100),Z480,Z480⟩,⟨Z1328,(R Z6318 u80 80),Z1328,Z1328⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7250 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4227⟩,⟨⟨Z653,Z5489,Z653,Z653⟩,⟨(R Z1574 u29 29),Z6732,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2649 116),(R Z7524 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4749 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4942,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z5738,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u117 117),Z6871,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7850,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5251 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z5958,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z7054,Z2177,Z2177⟩,Z3635⟩,⟨⟨(R u43 Z512 43),(R Z5379 u120 120),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1377,Z6422,Z1377,Z1377⟩,⟨(R Z2451 u127 127),Z7287,(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u7 Z707 7),(R (R Z5596 u60 60) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u94 94),Z6763,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7593 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4793⟩⟩,⟨⟨⟨Z159,(R Z4987 u117 117),Z159,Z159⟩,⟨(R u84 Z1007 84),Z5769,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1963 104),Z6900,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3372⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5286,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1198,(R Z6042 u80 80),Z1198,Z1198⟩,⟨(R u43 Z2243 43),(R Z7128 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3898⟩,⟨⟨Z557,(R Z5408 u117 117),Z557,Z557⟩,⟨Z1426,(R Z6542 u28 28),Z1426,Z1426⟩,⟨(R u57 Z2512 57),(R Z7403 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4561⟩,⟨⟨(R Z754 u80 80),(R Z5630 u60 60),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1703 65),(R Z6790 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2842 63),(R Z7649 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4864 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z5667 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u100 100),Z6823,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7741 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z5034 u60 60),Z270,Z270⟩,⟨Z1076,(R Z5825 u120 120),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z6961 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3443⟩,⟨⟨Z456,(R Z5324 u120 120),Z456,Z456⟩,⟨(R u121 Z1276 121),Z6178,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2306,Z7211,Z2306,Z2306⟩,(R Z4074 u100 100)⟩,⟨⟨Z621,Z5467,Z621,Z621⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6714,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2611,(R Z7465 u80 80),Z2611,Z2611⟩,(R (R Z4723 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4892 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R (R Z5696 u60 60) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,Z6848,Z1833,Z1833⟩,⟨(R u116 Z3105 116),Z7778,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z312 7),Z5214,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1124 u94 94),(R (R Z5848 u60 60) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z7013,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3505⟩,⟨⟨Z484,(R (R Z5360 u100 100) u120 120),Z484,Z484⟩,⟨(R Z1339 u94 94),(R Z6362 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u43 Z2402 43),Z7257,(R u43 Z2402 43),(R u43 Z2402 43)⟩,(R Z4243 u120 120)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5494,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1585,Z6744,Z1585,Z1585⟩,⟨Z2656,Z7535,Z2656,Z2656⟩,Z4774⟩⟩,⟨⟨⟨Z87,(R Z4949 u120 120),Z87,Z87⟩,⟨(R u84 Z945 84),(R Z5744 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,(R Z6886 u80 80),Z1931,Z1931⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5256 u60 60) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z5978,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u110 110),(R Z7068 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3649⟩,⟨⟨Z540,Z5392,Z540,Z540⟩,⟨Z1386,(R Z6454 u28 28),Z1386,Z1386⟩,⟨Z2461,(R Z7303 u80 80),Z2461,Z2461⟩,(R Z4459 u120 120)⟩,⟨⟨(R u7 Z716 7),Z5609,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z6773,Z1659,Z1659⟩,⟨(R u126 Z2816 126),Z7605,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4797 u60 60)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4996 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5774,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1977,Z6913,Z1977,Z1977⟩,Z3378⟩,⟨⟨(R u1 Z389 1),Z5293,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z6066,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2249 43),(R Z7134 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3974⟩,⟨⟨Z574,(R (R Z5413 u60 60) u117 117),Z574,Z574⟩,⟨Z1430,(R Z6566 u28 28),Z1430,Z1430⟩,⟨(R u57 Z2525 57),(R (R Z7413 u28 28) u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4659 u117 117)⟩,⟨⟨Z770,(R Z5635 u120 120),Z770,Z770⟩,⟨Z1714,(R Z6796 u28 28),Z1714,Z1714⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7689 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4836 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4845 u100 100) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z779,(R Z5643 u117 117),Z779,Z779⟩,⟨Z1729,Z6806,Z1729,Z1729⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7705,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5010 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5781 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1996 7),Z6928,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3386⟩,⟨⟨(R u65 Z418 65),(R Z5303 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),Z6098,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2260,Z7149,Z2260,Z2260⟩,(R Z4003 u100 100)⟩,⟨⟨Z582,(R Z5446 u100 100),Z582,Z582⟩,⟨(R u84 Z1435 84),Z6618,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2548 121),(R Z7437 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4879 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,(R (R Z5683 u100 100) u117 117),Z869,Z869⟩,⟨Z1771,Z6832,Z1771,Z1771⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7748 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z290,(R Z5044 u120 120),Z290,Z290⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5832 u117 117) u120 120),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),Z6988,(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,Z3469⟩,⟨⟨Z470,Z5346,Z470,Z470⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z6206,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7228 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R Z4116 u60 60)⟩,⟨⟨(R u93 Z631 93),Z5481,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1553,(R Z6721 u28 28),Z1553,Z1553⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),(R Z7483 u80 80),(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4921,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R (R (R Z5705 u60 60) u100 100) u120 120),Z908,Z908⟩,⟨Z1893,Z6857,Z1893,Z1893⟩,⟨Z3120,Z7800,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z319 71),(R Z5235 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5858 u60 60) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7026,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3525⟩,⟨⟨Z489,Z5368,Z489,Z489⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z6386,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z7268,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z4274⟩,⟨⟨Z683,(R (R Z5503 u117 117) u120 120),Z683,Z683⟩,⟨Z1614,Z6753,Z1614,Z1614⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7568 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4782 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z5761,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1951 104),(R Z6891 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3321⟩,⟨⟨(R u7 Z336 7),Z5270,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z5998,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2202 43),(R Z7081 u80 80),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3670⟩,⟨⟨Z546,Z5398,Z546,Z546⟩,⟨Z1392,Z6498,Z1392,Z1392⟩,⟨(R u104 Z2485 104),(R Z7359 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R Z4492 u100 100)⟩,⟨⟨(R u7 Z725 7),(R Z5614 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z6782 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2827 63),Z7627,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4851,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z5648 u60 60) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z6810,Z1746,Z1746⟩,⟨(R u57 Z2947 57),Z7714,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5018 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,Z5817,Z1046,Z1046⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z6936 u28 28) u80 80),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3415⟩,⟨⟨(R u65 Z427 65),(R (R Z5310 u60 60) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),Z6126,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2287,(R (R Z7192 u28 28) u80 80),Z2287,Z2287⟩,Z4028⟩,⟨⟨(R Z594 u80 80),(R (R Z5451 u100 100) u120 120),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1439,Z6658,Z1439,Z1439⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7446 u28 28) u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R Z5688 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1814 u100 100),(R Z6839 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7755 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z294,(R (R Z5052 u60 60) u117 117),Z294,Z294⟩,⟨Z1105,(R Z5839 u117 117),Z1105,Z1105⟩,⟨Z2083,(R Z6997 u28 28),Z2083,Z2083⟩,Z3488⟩,⟨⟨Z477,(R Z5352 u100 100),Z477,Z477⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6298 u80 80),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2339,Z7244,Z2339,Z2339⟩,Z4195⟩,⟨⟨(R u93 Z644 93),(R Z5485 u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u63 Z1563 63),Z6727,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u116 Z2645 116),Z7508,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4937,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,(R Z5715 u60 60),Z928,Z928⟩,⟨Z1902,Z6865,Z1902,Z1902⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7829,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5247 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R Z5866 u60 60) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z7045,Z2164,Z2164⟩,Z3611⟩,⟨⟨Z493,Z5376,Z493,Z493⟩,⟨Z1373,(R Z6410 u28 28),Z1373,Z1373⟩,⟨(R (R Z2448 u107 107) u127 127),Z7274,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,(R Z4303 u120 120)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5592 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1639,Z6757,Z1639,Z1639⟩,⟨Z2731,(R Z7589 u28 28),Z2731,Z2731⟩,Z4789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4981,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5765 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,Z6895,Z1957,Z1957⟩,Z3353⟩,⟨⟨(R u7 Z342 7),(R Z5274 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z6018,Z1182,Z1182⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),Z7103,(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,Z3866⟩,⟨⟨Z551,Z5403,Z551,Z551⟩,⟨Z1423,Z6522,Z1423,Z1423⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7399 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,(R (R Z4506 u60 60) u100 100)⟩,⟨⟨(R u71 Z748 71),Z5627,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z6786 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2836 63),(R Z7644 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R Z5661 u60 60) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z6815,Z1758,Z1758⟩,⟨(R u121 Z2952 121),(R Z7733 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z267,Z5031,Z267,Z267⟩,⟨(R u93 Z1054 93),(R Z5821 u60 60),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2019 71),(R Z6943 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3427⟩,⟨⟨Z446,Z5321,Z446,Z446⟩,⟨(R u121 Z1270 121),Z6142,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z7205 u28 28),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z4055⟩,⟨⟨(R Z598 u80 80),(R Z5462 u60 60),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u93 Z1485 93),Z6698,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u116 Z2598 116),(R Z7454 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z4716 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4889,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z5693 u100 100),Z897,Z897⟩,⟨Z1820,(R Z6844 u28 28),Z1820,Z1820⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7767 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5206 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,(R Z5844 u120 120),Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z7005,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3500⟩,⟨⟨Z481,(R Z5357 u100 100),Z481,Z481⟩,⟨(R Z1336 u94 94),(R Z6338 u80 80),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7253 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4232⟩,⟨⟨Z654,(R Z5490 u117 117),Z654,Z654⟩,⟨(R u93 Z1580 93),(R Z6733 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2651,(R Z7527 u28 28),Z2651,Z2651⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4944,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R Z5740 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1921 u117 117),Z6878,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z328 71),(R Z5253 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5962,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u110 110),(R Z7058 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3641⟩,⟨⟨Z514,(R Z5380 u60 60),Z514,Z514⟩,⟨Z1379,Z6434,Z1379,Z1379⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7293 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4422 u100 100)⟩,⟨⟨(R u7 Z710 7),Z5602,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6764 u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7594 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4794⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4988 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5770 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1966 104),(R Z6907 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3373⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5288 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1202,Z6046,Z1202,Z1202⟩,⟨(R u43 Z2244 43),(R Z7129 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3931⟩,⟨⟨Z559,(R Z5409 u120 120),Z559,Z559⟩,⟨Z1427,(R Z6546 u28 28),Z1427,Z1427⟩,⟨(R u57 Z2515 57),(R Z7404 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4563⟩,⟨⟨Z759,Z5632,Z759,Z759⟩,⟨(R u65 Z1704 65),Z6793,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2843 63),(R Z7651 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4865 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R Z5668 u100 100) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),Z6826,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2957 121),(R Z7742 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z286,Z5037,Z286,Z286⟩,⟨Z1077,(R Z5826 u60 60),Z1077,Z1077⟩,⟨(R u104 Z2058 104),Z6964,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3445⟩,⟨⟨Z457,(R Z5325 u60 60),Z457,Z457⟩,⟨(R u121 Z1277 121),Z6182,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z7217 u28 28),Z2310,Z2310⟩,Z4079⟩,⟨⟨(R Z625 u29 29),Z5468,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6715,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2613,(R Z7468 u80 80),Z2613,Z2613⟩,(R (R Z4724 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4896 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),(R (R Z5698 u100 100) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),Z6849,(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨(R u116 Z3106 116),Z7779,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z315 7),Z5215,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R (R Z5850 u60 60) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),Z7016,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3517⟩,⟨⟨Z485,(R (R Z5361 u60 60) u100 100),Z485,Z485⟩,⟨(R Z1340 u94 94),Z6366,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u63 Z2404 63),Z7258,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z4246 u60 60)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5496 u120 120),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1590 93),Z6745,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2657,Z7542,Z2657,Z2657⟩,Z4778⟩⟩,⟨⟨⟨Z88,(R Z4950 u60 60),Z88,Z88⟩,⟨(R u84 Z947 84),(R Z5745 u60 60),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6887,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z332 71),Z5262,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z5982,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u110 110),(R (R Z7072 u28 28) u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3661⟩,⟨⟨(R Z541 u107 107),(R Z5393 u117 117),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1388,Z6462,Z1388,Z1388⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7322 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4462 u60 60)⟩,⟨⟨(R u7 Z719 7),Z5610,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z6775,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2818 126),Z7608,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4999 u100 100) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5776 u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1990 7),Z6918,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3380⟩,⟨⟨(R u1 Z392 1),(R Z5294 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z6070,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2251 43),(R Z7136 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3982⟩,⟨⟨Z575,(R (R Z5415 u60 60) u120 120),Z575,Z575⟩,⟨(R u84 Z1431 84),Z6570,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2535 121),(R Z7415 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4663 u120 120)⟩,⟨⟨Z771,Z5638,Z771,Z771⟩,⟨Z1718,Z6797,Z1718,Z1718⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7690 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4838 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29323 ok29323)
