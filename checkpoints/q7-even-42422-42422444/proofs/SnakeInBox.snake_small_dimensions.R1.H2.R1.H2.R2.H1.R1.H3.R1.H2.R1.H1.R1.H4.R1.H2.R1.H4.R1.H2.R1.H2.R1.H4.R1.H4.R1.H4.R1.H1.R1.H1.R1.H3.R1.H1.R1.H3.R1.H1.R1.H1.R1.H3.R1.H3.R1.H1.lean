import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s42342 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98966248153112) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 981886979388424246) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 1130522263792844822) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 891789699013197836) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 131948912394247) (lf 221195) (lf 221195)) (node (lf 1351717) (lf 125358554169402) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1130522265135022122) (lf 57730333745221) (lf 57730333745221)) (node (lf 202317723713584) (lf 855785094336987158) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013707411) (lf 7379562406379015110684) (lf 12013707411) (lf 12013707411)) (node (lf 24741897609229) (lf 136353670594636) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429390024) (lf 7453115184498247565320) (lf 131956429390024) (lf 131956429390024)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007063) (lf 109963242962998) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170899) (lf 1130484879457419272) (lf 12148170899) (lf 12148170899)) (node (lf 136903761928345) (lf 7231979435594699227144) (lf 136903761928345) (lf 136903761928345)) (node (lf 3211583) (lf 909835983359918150) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204359) (lf 109963243479112) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104918) (lf 105561572507702) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 137999044902938) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 7305604288900155785236) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552835717) (lf 8043618169236979400728) (lf 112711552835717) (lf 112711552835717)) (node (lf 8412526040113556504708) (lf 1080966172667363386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829174317131) (lf 138003608961118) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859763) (lf 8781541974282720559126) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 136354743943196) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288719399) (lf 16644735102) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 5903633718300100444168) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178773) (lf 101166479114282) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 136352328220736) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 137997836943368) (lf 12416622745) (lf 12416622745)) (node (lf 15101305051) (lf 7969903241739952013320) (lf 15101305051) (lf 15101305051)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 102263641948218) (lf 4630683653) (lf 4630683653)) (node (lf 123705863954589) (lf 126450951569462) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747322053) (lf 137999447556128) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175177957) (lf 891813891221798932) (lf 16175177957) (lf 16175177957))) (node (node (lf 647215) (lf 1080989265095950360) (lf 647215) (lf 647215)) (node (lf 11879637129) (lf 1117015865775882304) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 1130525565414785092) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 7010528447911373914144) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 94565113970732) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 126459139047526) (lf 12819226791) (lf 12819226791)) (node (lf 14967005383) (lf 6125039683181291503624) (lf 14967005383) (lf 14967005383)) (node (lf 3178785) (lf 1071961177267748926) (lf 3178785) (lf 3178785))) (node (node (lf 120409073885339) (lf 126458065748070) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004372998078634) (lf 1130512367516958732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451359) (lf 675616916899020812) (lf 69825364451359) (lf 69825364451359)) (lf 3490145))) (node (node (node (lf 581639) (lf 15302557831) (lf 581639) (lf 581639)) (node (lf 8265006124671624741008) (lf 864793390150582330) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027628456416746422278) (lf 138001058676774) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076833871) (lf 6493974572352735019030) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940489) (lf 116560313417756) (lf 9731940489) (lf 9731940489)) (node (lf 58827831894059) (lf 136353670561864) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 138003205652568) (lf 5302214727) (lf 5302214727)) (node (lf 1157561459784024256) (lf 8781623044573571514400) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143619768329) (lf 136353670332460) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702701) (lf 16845438984) (lf 11879702701) (lf 11879702701)) (node (lf 14564368537) (lf 7305658325498614562824) (lf 14564368537) (lf 14564368537)) (node (lf 3309867) (lf 8781541996272953114686) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397517) (lf 131956697628784) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 1130507970007253012) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321433) (lf 7969759128750899150860) (lf 15101321433) (lf 15101321433)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 116558434197528) (lf 286727) (lf 286727)) (node (lf 6375596055) (lf 102261695397942) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695649) (lf 1130491477735243802) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307497435301) (lf 1071933684510949388) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 24740152582149) (lf 702645113209454616) (lf 24740152582149) (lf 24740152582149)) (node (lf 15369281699) (lf 8486484160886587736122) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 138001058758704) (lf 13490512069) (lf 13490512069)) (node (lf 16175194289) (lf 101165136936982) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013756563) (lf 1116998271173656604) (lf 12013756563) (lf 12013756563)) (node (lf 97318390292621) (lf 125358957035610) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429357200) (lf 5682263782215928414216) (lf 131956429357200) (lf 131956429357200)) (node (lf 3326217) (lf 7969876236634862157862) (lf 3326217) (lf 3326217))) (node (node (lf 101715094446217) (lf 12080463926) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973740181) (lf 1130493675550572552) (lf 101716973740181) (lf 101716973740181)) (node (lf 190221820584010) (lf 855758702970912776) (lf 190221820584010) (lf 190221820584010)) (node (lf 3375425) (lf 999907975907491910) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 102258474139655) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 15302557750) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 1130496975696117792) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 7231844334202947633172) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 918828891648401540) (lf 8043645190834743672856) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10847144907794593103878) (lf 1080966173606936634) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 1130511271360757822) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040055) (lf 1071939182069088278) (lf 2040055) (lf 2040055))) (node (node (lf 117108257235077) (lf 1035913684658733084) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243499) (lf 8855473103149164445786) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 828744803935240200) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211543) (lf 1071957878195994672) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 125357748813896) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 1130485979237498892) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 8781623031379431981064) (lf 15101305045) (lf 15101305045)) (lf 3195211))) (node (node (node (lf 11074084997) (lf 105560230330375) (lf 11074084997) (lf 11074084997)) (node (lf 88521223381137) (lf 16643866678) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907571875973) (lf 1130500274499485732) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676909) (lf 7305793440084505690132) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 1117019161626460184) (lf 1433745) (lf 1433745)) (node (lf 12416491657) (lf 1035933474525855808) (lf 12416491657) (lf 12416491657)) (node (lf 15906480331) (lf 1130514570432561222) (lf 15906480331) (lf 15906480331)) (node (lf 1941725) (lf 972878685319921696) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856673923090) (lf 7379535393577343860780) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1450033) (lf 136355549839472) (lf 1450033) (lf 1450033)) (node (lf 16577519767) (lf 7231844327605877866504) (lf 16577519767) (lf 16577519767)) (node (lf 3178789) (lf 999907981276201030) (lf 3178789) (lf 3178789))) (node (node (lf 837756402579759250) (lf 14228553854) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9224227823600260169882) (lf 137998105378828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321435) (lf 7305604284502109274124) (lf 15101321435) (lf 15101321435)) (lf 3342697))) (node (node (node (lf 1630343) (lf 119853881704455) (lf 1630343) (lf 1630343)) (node (lf 2885984291) (lf 8043681238323460374586) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 1130514568285077542) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361574202983892762670) (lf 8191075027137100775446) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715081) (lf 981870486713974812) (lf 10805715081) (lf 10805715081)) (node (lf 90068884532267569981440010) (lf 136354744303688) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1130534363252768862) (lf 7449731143) (lf 7449731143)) (node (lf 3219847) (lf 7969759141945038684196) (lf 3219847) (lf 3219847))) (node (node (lf 48930482233365) (lf 8486511174787770613804) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953460909) (lf 16845635616) (lf 12953460909) (lf 12953460909)) (node (lf 16711885001) (lf 7010528434717234380808) (lf 16711885001) (lf 16711885001)) (node (lf 3178801) (lf 999903577860980798) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682645) (lf 136354878357606) (lf 121506840682645) (lf 121506840682645)) (node (lf 864796144299262110) (lf 1130534358286712852) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490593) (lf 7969786150348663422988) (lf 141302345490593) (lf 141302345490593)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 1035911486239457304) (lf 286739) (lf 286739)) (node (lf 12819112095) (lf 918839882200645686) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231119008) (lf 1130500273828397082) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1062975421309026468) (lf 828744804740546580) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000834017446539126980612) (lf 1035926880543096856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611185285) (lf 1008908579568877626) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125705) (lf 1130514568956166192) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056439) (lf 8781505945485701529622) (lf 2056439) (lf 2056439))) (node (node (lf 10182728842672787832836) (lf 1117002669220233244) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 130303739076749) (lf 15302557802) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 828743704423596040) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 891803992664358950) (lf 3260685) (lf 3260685))) (node (node (lf 119307817394313) (lf 900825490670551104) (lf 119307817394313) (lf 119307817394313)) (node (lf 101167217918100) (lf 138001058430984) (lf 101167217918100) (lf 101167217918100)) (node (lf 122610245066907) (lf 8191237149027105013768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506497) (lf 999917871512141912) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 15301926966) (lf 872488965) (lf 872488965)) (node (lf 53328528744465) (lf 1035947767908483126) (lf 53328528744465) (lf 53328528744465)) (node (lf 8338874188302428700867) (lf 104464342564896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720617126) (lf 720657311219318804) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 139271) (lf 1117002668951797784) (lf 139271) (lf 139271)) (node (lf 11745419427) (lf 1117004870659440704) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385855918090) (lf 1130522266477199422) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140754200477912) (lf 7305631313796454940698) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 117110136348821) (lf 900818893063913516) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 119855224012890) (lf 7449600047) (lf 7449600047)) (node (lf 990909030104334484) (lf 7969669054559328321544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3424537) (lf 891809490222497840) (lf 3424537) (lf 3424537))) (node (node (lf 85232590831888008332066826) (lf 136352865091656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 1130493675819008012) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 7010429357724455305228) (lf 14832803997) (lf 14832803997)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 116561655423048) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454621) (lf 16644030518) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 1130512369127571492) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929895) (lf 8191246162823429537812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95668115996806) (lf 6862963500321660567580) (lf 95668115996806) (lf 95668115996806)) (node (lf 96768164659336) (lf 1080969471202246720) (lf 96768164659336) (lf 96768164659336)) (node (lf 14832738501) (lf 138001997692998) (lf 14832738501) (lf 14832738501)) (node (lf 210015244632126) (lf 7969849211738563002400) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10268893331) (lf 837764097147093036) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672337) (lf 136354877751398) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108004269683425430) (lf 720650714149552136) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3227943) (lf 111063023288394) (lf 3227943) (lf 3227943))) (node (node (lf 981886983952621714) (lf 125359359426656) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 69823350956091) (lf 1130488178797658132) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 7305631306099873546252) (lf 1843297) (lf 1843297)) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 136354475335776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12013838499) (lf 8855337977568157040698) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1130534359494672422) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131957436235950) (lf 6493992586751244533782) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1319057) (lf 85770363125788) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 1035937873914544200) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13758963857) (lf 5534653800828964536328) (lf 13758963857) (lf 13758963857)) (node (lf 3285391) (lf 792723701350400036) (lf 3285391) (lf 3285391))) (node (node (lf 88520954929301) (lf 1117019162968637484) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 16845766704) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930389) (lf 7969786148149640167432) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309873) (lf 8191246189211708604484) (lf 3309873) (lf 3309873))) (node (node (lf 990879889489084556) (lf 12080627818) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356162593) (lf 1130494776001740822) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821465) (lf 909828289194442764) (lf 17248821465) (lf 17248821465)) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 1035913685262712860) (lf 1106053) (lf 1106053)) (node (lf 14966579355) (lf 125357210992694) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1130512368456482842) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 675621314945531924) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479126669) (lf 864774695634255896) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369281669) (lf 1035930175990972474) (lf 15369281669) (lf 15369281669)) (node (lf 14564270217) (lf 1130534360165761072) (lf 14564270217) (lf 14564270217)) (node (lf 2056419) (lf 8781532967083465801750) (lf 2056419) (lf 2056419))) (node (node (lf 117108257235091) (lf 981870489130188828) (lf 117108257235091) (lf 117108257235091)) (node (lf 1062944631225090188) (lf 1080990368634110054) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 7453151213295266594824) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 828759099868315690) (lf 3244303) (lf 3244303))) (node (node (lf 7969822190145161576596) (lf 125357211942976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 170428463505446) (lf 1130514566271811592) (lf 170428463505446) (lf 170428463505446)) (node (lf 9224371956933029675162) (lf 7969885227341442498568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 864793387331960839) (lf 1409392645) (lf 1409392645)) (node (lf 87046201075363972919820304) (lf 136354475016246) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571876035) (lf 1130512368859136032) (lf 125907571876035) (lf 125907571876035)) (node (lf 197919610052680) (lf 765693307493105684) (lf 197919610052680) (lf 197919610052680))) (node (node (lf 385035) (lf 1026943870544117784) (lf 385035) (lf 385035)) (node (lf 11879637157) (lf 981890278997311552) (lf 11879637157) (lf 11879637157)) (node (lf 13691871426) (lf 1130534361105285182) (lf 13691871426) (lf 13691871426)) (node (lf 140754200232120) (lf 882790196339834906) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 7822230220957885309074) (lf 837764092583657516) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040468655) (lf 136354475262048) (lf 16040468655) (lf 16040468655)) (node (lf 14967054487) (lf 5903651732698609958920) (lf 14967054487) (lf 14967054487)) (node (lf 3244315) (lf 909831590682116158) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 136353133527116) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 12349177868) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034767) (lf 6272568601973985820684) (lf 53332690034767) (lf 53332690034767)) (lf 3318163))) (node (node (node (lf 1105927) (lf 109960223342664) (lf 1105927) (lf 1105927)) (node (lf 7084274890716363292816) (lf 8043645209526441345082) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8412670170696942895236) (lf 1130534359360454692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574823) (lf 972858890352525332) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473613) (lf 8855211860285916020764) (lf 3288473613) (lf 3288473613)) (node (lf 1400875) (lf 1080969472141819968) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 138002266128458) (lf 15906480269) (lf 15906480269)) (node (lf 17249018049) (lf 882793494874718240) (lf 17249018049) (lf 17249018049))) (node (node (lf 1253401) (lf 1116998272247398444) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126800) (lf 136354877915238) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287234073) (lf 7305649318299359805448) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162411) (lf 7969876249829001691198) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 136354475704416) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 1130496974890811412) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818464) (lf 8781388846397831544844) (lf 193520556818464) (lf 193520556818464)) (lf 3408241))) (node (node (node (lf 10268844169) (lf 1080990361923141643) (lf 10268844169) (lf 10268844169)) (node (lf 15235080355) (lf 8486421110491804434490) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1130507971483648042) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 747680008495218710) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 8043618171436002656284) (lf 1812111379) (lf 1812111379)) (node (lf 102266259726498) (lf 1117024662405906504) (lf 102266259726498) (lf 102266259726498)) (node (lf 16175079625) (lf 6272523563778688778248) (lf 16175079625) (lf 16175079625)) (node (lf 3482023) (lf 7010528451209908797478) (lf 3482023) (lf 3482023))) (node (node (lf 88520954929289) (lf 94566456573996) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174686353) (lf 16845979722) (lf 16174686353) (lf 16174686353)) (node (lf 136903762026649) (lf 909828288926007304) (lf 136903762026649) (lf 136903762026649)) (node (lf 3391803) (lf 972885278631592004) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 864793387331960886) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 1130507970141470742) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397716005191840) (lf 7305793435686459179020) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 83571943604235))))) (node (node (node (node (node (lf 155653) (lf 83571943850008) (lf 155653) (lf 155653)) (node (lf 4228112411) (lf 1008908577555300406) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744817) (lf 1130525562327777302) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 8781541968785162420236) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 954848893110288408) (lf 352267) (lf 352267)) (node (lf 1315075282931302404) (lf 116560715661370) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 48933166948361) (lf 1130525563669954602) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194349) (lf 882806692101259286) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 8043645193033766928412) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 136354744336460) (lf 26941055082509) (lf 26941055082509)) (node (lf 123158994157712) (lf 7969624018563054534664) (lf 123158994157712) (lf 123158994157712)) (node (lf 3227913) (lf 7969849215037097885734) (lf 3227913) (lf 3227913))) (node (node (lf 88520954912905) (lf 14228553782) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824099) (lf 1130485978969063432) (lf 12550824099) (lf 12550824099)) (node (lf 9150593986187708924056) (lf 7305766411889671651336) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3244351) (lf 8781560015069509140550) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 14228553863) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 136352864206902) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1130534358689366042) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 6493974571253223391252) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 837753100688637976) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368103) (lf 136351924961338) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 16845832296) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 972859989864153110) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 1035913683316555804) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 1008926170412744794) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 6051207670890045292552) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195157) (lf 1071957877793341482) (lf 3195157) (lf 3195157))) (node (node (lf 50029859676187) (lf 105565196894272) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 1130534357481406472) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 909801898499457032) (lf 14832853205) (lf 14832853205)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 102261695397899) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910169) (lf 1080990361923141686) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840344261) (lf 1130534359092019232) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177933) (lf 972878684514615316) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370723245044590002182) (lf 136354743910424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416508041) (lf 1008911878103760960) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 13154189380) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056413) (lf 855785095008075808) (lf 2056413) (lf 2056413))) (node (node (lf 30238247673875) (lf 136350985011244) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 131956697071722) (lf 16040452263) (lf 16040452263)) (node (lf 16577716423) (lf 6493974564656153624584) (lf 16577716423) (lf 16577716423)) (node (lf 3211553) (lf 891820490707484740) (lf 3211553) (lf 3211553))) (node (node (lf 102815008776339) (lf 14228553834) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004372998078618) (lf 1130514566540247052) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12913153249393756454942) (lf 828747003226963980) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3514795))) (node (node (node (lf 1122439) (lf 126458065379430) (lf 1122439) (lf 1122439)) (node (lf 8265006124671490523280) (lf 8855301948771138011194) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98531217785703672605851654) (lf 1130507971215212582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324303) (lf 828750302432985110) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715085) (lf 136351522717724) (lf 10805715085) (lf 10805715085)) (node (lf 90067113590792198824411146) (lf 981894677043822664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 130856380121176) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 8781650066171335786528) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233367) (lf 8486484153190006341676) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030849709) (lf 16845471756) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272265) (lf 7969741112153366380552) (lf 15101272265) (lf 15101272265)) (node (lf 3375405) (lf 7969903271426765963326) (lf 3375405) (lf 3375405))) (node (node (lf 86322065875085) (lf 16644866228) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299262110) (lf 1130512368053829652) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179297) (lf 765688909446594572) (lf 123710025179297) (lf 123710025179297)) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 981868290710913048) (lf 548871) (lf 548871)) (node (lf 6375858207) (lf 136351924568118) (lf 6375858207) (lf 6375858207)) (node (lf 141300197630113) (lf 1130493676758532122) (lf 141300197630113) (lf 141300197630113)) (node (lf 129757741859012) (lf 5903633724897170210836) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 42334217805837) (lf 1116987275788779544) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565667) (lf 981886980462428218) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1130507971886301232) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177905) (lf 1071957876451164182) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161240211) (lf 864776898818342940) (lf 14161240211) (lf 14161240211)) (node (lf 95119232770189) (lf 136354073313370) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 5903624711100845686792) (lf 1745107) (lf 1745107)) (node (lf 3178765) (lf 882796793409601574) (lf 3178765) (lf 3178765))) (node (node (lf 119307280490633) (lf 16644472886) (lf 119307280490633) (lf 119307280490633)) (node (lf 99517816152213) (lf 1130494775062216712) (lf 99517816152213) (lf 99517816152213)) (node (lf 190221820583962) (lf 8781505937789120135176) (lf 190221820583962) (lf 190221820583962)) (node (lf 3408193) (lf 1071965570348154950) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 105557411676171) (lf 1597603) (lf 1597603)) (node (lf 35736342732817) (lf 126458065109046) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235342531) (lf 1130500274231050272) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 7305631310497920057364) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918828892453732493) (lf 1026926278357811224) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10847144912192639614982) (lf 136351925125178) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979607107) (lf 1130512370872401982) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023655) (lf 828750302701420570) (lf 2023655) (lf 2023655))) (node (node (lf 117110136316053) (lf 136349911695388) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 1035947769519194202) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573217476) (lf 7010438362724686807048) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3227927) (lf 7969849220534656024624) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 1035937877538422856) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184537) (lf 1130488178260787212) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305037) (lf 999873891047030792) (lf 15101305037) (lf 15101305037)) (lf 3260747))) (node (node (node (lf 13221568645) (lf 1080969471201902599) (lf 13221568645) (lf 13221568645)) (node (lf 123705863938201) (lf 8456585270) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377247941) (lf 138001058660388) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906480301) (lf 882786897804951572) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302663) (lf 136349643259928) (lf 1302663) (lf 1302663)) (node (lf 12416589961) (lf 8855473088855513284672) (lf 12416589961) (lf 12416589961)) (node (lf 13758980237) (lf 1130522267014070342) (lf 13758980237) (lf 13758980237)) (node (lf 140754267504860) (lf 999900283084193824) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10256632912558071889926) (lf 8043618180232095678508) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35737416622125) (lf 131956697186416) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568621060294) (lf 7305631303900850290696) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3227941) (lf 108864000032838) (lf 3227941) (lf 3227941))) (node (node (lf 981871590655615122) (lf 125358956773466) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564735) (lf 130851279847436) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 828750301761896460) (lf 15101321375) (lf 15101321375)) (lf 3391851))) (node (node (node (lf 1122313) (lf 119855827992666) (lf 1122313) (lf 1122313)) (node (lf 2886000675) (lf 8265042167208377647162) (lf 2886000675) (lf 2886000675)) (node (lf 13490512067) (lf 1130522264866586662) (lf 13490512067) (lf 13490512067)) (node (lf 132507192058031) (lf 720658410730946582) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 1035913683047727132) (lf 11879456905) (lf 11879456905)) (node (lf 102816082665643) (lf 1035937872572366920) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 15972810856) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 765702103586127908) (lf 3227907) (lf 3227907))) (node (node (lf 48929945329673) (lf 136354744074284) (lf 48929945329673) (lf 48929945329673)) (node (lf 11879686289) (lf 16845668388) (lf 11879686289) (lf 11879686289)) (node (lf 14564270233) (lf 7305676339897124077576) (lf 14564270233) (lf 14564270233)) (node (lf 3211569) (lf 1071961172301643838) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682637) (lf 126455917822054) (lf 121506840682637) (lf 121506840682637)) (node (lf 105565935485086) (lf 1130488178931875862) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305049) (lf 792710507210866700) (lf 15101305049) (lf 15101305049)) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 136349643497496) (lf 548883) (lf 548883)) (node (lf 14966595743) (lf 116561117970486) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231053472) (lf 138001058578458) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 129757741613220) (lf 7010438369321756573716) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 81000834017453136398098442) (lf 98966247915544) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15369347237) (lf 125356808683578) (lf 15369347237) (lf 15369347237)) (node (lf 14564270277) (lf 1130522265537675312) (lf 14564270277) (lf 14564270277)) (node (lf 2023651) (lf 7305793441184017317910) (lf 2023651) (lf 2023651))) (node (node (lf 10182728842672787832836) (lf 900805695837372444) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 792728653582860428) (lf 131956697890928) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794259) (lf 7010429355525432049672) (lf 1794259) (lf 1794259)) (node (lf 3293453) (lf 8781559997477323096102) (lf 3293453) (lf 3293453))) (node (node (lf 119309428072601) (lf 116561118920768) (lf 119309428072601) (lf 119309428072601)) (node (lf 99517749035156) (lf 1130507969201946632) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610245001371) (lf 882780300735184904) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522881) (lf 1071975465952804952) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 9060565046) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 119853881704502) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953832472922519257092) (lf 1130507970812559392) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 7305658332095684329492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 125358553890840) (lf 253969) (lf 253969)) (node (lf 15503515811) (lf 125358554218560) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 1130525565012131902) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140754200477880) (lf 855785094605422618) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 117110136283269) (lf 116560313548844) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702699) (lf 1080983765792981082) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573102740) (lf 8191029983444245594120) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3522841) (lf 972874283515314224) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897477251082) (lf 109963243405384) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 1130494775330652172) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 7305577262904345001996) (lf 14832738461) (lf 14832738461)) (lf 3211615))) (node (node (node (lf 11074183301) (lf 1008916276754251848) (lf 11074183301) (lf 11074183301)) (node (lf 106113677861009) (lf 7379562422871689527354) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172896167502018) (lf 1130514568150859812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574827) (lf 891794097059708948) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 7379472334386467536924) (lf 1187857) (lf 1187857)) (node (lf 101166211170440) (lf 136352327614528) (lf 101166211170440) (lf 101166211170440)) (node (lf 15906480325) (lf 1130534361642156102) (lf 15906480325) (lf 15906480325)) (node (lf 210015244501054) (lf 855771897110446112) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 10671562903) (lf 7379562415175108132908) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446929) (lf 126452293779558) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568620961942) (lf 8781370829800298774536) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3260711) (lf 118759604682840) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 1035951071677956192) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 1130491477332590612) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018337) (lf 7010501415318493364236) (lf 53332690018337) (lf 53332690018337)) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 131956697260144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15235063971) (lf 1117002671233499194) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 1130500274902138922) (lf 1646665) (lf 1646665)) (node (lf 16108085422) (lf 7969732112650693017622) (lf 16108085422) (lf 16108085422))) (node (node (lf 1450129) (lf 7084387479601361141788) (lf 1450129) (lf 1450129)) (node (lf 95669055742114) (lf 1080973869248757832) (lf 95669055742114) (lf 95669055742114)) (node (lf 16175079629) (lf 5682227753418909384712) (lf 16175079629) (lf 16175079629)) (node (lf 3293443) (lf 101166076461092) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 1035922480751755308) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030833297) (lf 2056376) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622493337) (lf 855785093397463048) (lf 123709622493337) (lf 123709622493337)) (node (lf 3359031) (lf 891820485338775620) (lf 3359031) (lf 3359031))) (node (node (lf 990878240020267148) (lf 136355549446256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926223028272) (lf 1130496975025029142) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272225) (lf 972878683977744396) (lf 15101272225) (lf 15101272225)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 136349911932956) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 1035933474257109046) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 1130514567479771162) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 828747003763834900) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552868493) (lf 136349642833944) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229502117) (lf 8855473085556978401338) (lf 125906229502117) (lf 125906229502117)) (node (lf 972888033719779464) (lf 138001461477438) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056403) (lf 7969885235038023893014) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626131) (lf 1026943870812553244) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062946280693858444) (lf 136354878619750) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 7969660047360073564168) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 7969786166841337839658) (lf 3260687) (lf 3260687))) (node (node (lf 7969822186296669536392) (lf 1035933479491911744) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 170428463505430) (lf 1130522262853320712) (lf 170428463505430) (lf 170428463505430)) (node (lf 9224371956933029609626) (lf 8191246156226359771144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 864793387331960843) (lf 2483134469) (lf 2483134469)) (node (lf 87046201075363972919787536) (lf 123153758814262) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289283) (lf 1130514567882424352) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 7305703368091958116372) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 1117015863091527704) (lf 647179) (lf 647179)) (node (lf 12416508069) (lf 8855419045659984740416) (lf 12416508069) (lf 12416508069)) (node (lf 14631403723) (lf 1130512371275055172) (lf 14631403723) (lf 14631403723)) (node (lf 2056411) (lf 7969885237237047148570) (lf 2056411) (lf 2056411))) (node (node (lf 7822230218758660702340) (lf 864785690750533676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 126459138883686) (lf 11745452199) (lf 11745452199)) (node (lf 16577667271) (lf 828747002958528520) (lf 16577667271) (lf 16577667271)) (node (lf 3277083) (lf 972881985465417790) (lf 3277083) (lf 3277083))) (node (node (lf 120407194837147) (lf 119860995981402) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 138001058463756) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 6493929530858903093260) (lf 69825498701915) (lf 69825498701915)) (lf 3375457))) (node (node (node (lf 73735) (lf 1080973870792310856) (lf 73735) (lf 73735)) (node (lf 8264866511433774596240) (lf 8265006138411358617658) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8412670172896167501956) (lf 1130496976098770982) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129856897103) (lf 999880488116797460) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214731785) (lf 1116987276057215004) (lf 2214731785) (lf 2214731785)) (node (lf 32438747504683) (lf 136352327778368) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 130855440597066) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248952545) (lf 7969885240535582031904) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143619768341) (lf 864785694911365164) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494649641645491191824) (lf 136355548889194) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272277) (lf 7969732104954111623176) (lf 15101272277) (lf 15101272277)) (node (lf 3195179) (lf 882809987549134910) (lf 3195179) (lf 3195179))) (node (node (lf 18143888187405) (lf 123157382938720) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608856825886) (lf 1130500273425743892) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457315872) (lf 7305658327697637818380) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457393))) (node (node (node (lf 13490135177) (lf 136354877988966) (lf 13490135177) (lf 13490135177)) (node (lf 12013887651) (lf 918836585679126586) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 1130511270018580522) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856913457) (lf 6494019608349008805910) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812127763) (lf 837755299711893532) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 1080973870188331080) (lf 1417261) (lf 1417261)) (node (lf 15101141137) (lf 6493884492663606050824) (lf 15101141137) (lf 15101141137)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349911) (lf 1117024660526858284) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497320592) (lf 16846143582) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930377) (lf 972878683709308936) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440955) (lf 999906876395864132) (lf 3440955) (lf 3440955))) (node (node (lf 2214846487) (lf 900822184887795766) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 1130511268676403222) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 882782499758440460) (lf 15504023779) (lf 15504023779)) (lf 126452897726475))))) (node (node (node (node (node (lf 286725) (lf 864774700399067160) (lf 286725) (lf 286725)) (node (lf 6375596059) (lf 125356808290358) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 137998776467478) (lf 106115288670369) (lf 106115288670369)) (node (lf 1035953273856082082) (lf 7969903243938975268876) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 614411) (lf 1026906487148216344) (lf 614411) (lf 614411)) (node (lf 11611185315) (lf 136353670447162) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 138000118644778) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248952559) (lf 891813891356016662) (lf 17248952559) (lf 17248952559))) (node (node (lf 10403111059) (lf 1026926278626246684) (lf 10403111059) (lf 10403111059)) (node (lf 1351106279510458404) (lf 8855473095452583051340) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 131955087179920) (lf 630578721601978376) (lf 131955087179920) (lf 131955087179920)) (node (lf 3260681) (lf 8781505954281794551846) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349909) (lf 119858847760438) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824083) (lf 1130488177992351752) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7969849198544423469064) (lf 1794139) (lf 1794139)) (node (lf 3277119) (lf 8191327255104513048646) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 126455917895782) (lf 1597575) (lf 1597575)) (node (lf 53328528793629) (lf 109959619084342) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 1130493677161185312) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 828750302298767380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774704907479523460) (lf 1116994972370288664) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 30239724199971) (lf 102263037968442) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979623499) (lf 15973417070) (lf 58829979623499) (lf 58829979623499)) (node (lf 1126035161941164210) (lf 8781623039076013375510) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117108525703317) (lf 8855473069064303984668) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 136354744451162) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237781) (lf 6124994647185017716744) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227925) (lf 8781505956480817807402) (lf 3227925) (lf 3227925))) (node (node (lf 32437539397651) (lf 116561655791688) (lf 32437539397651) (lf 32437539397651)) (node (lf 136901614280857) (lf 81373255860236) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853197) (lf 8191327221019652587528) (lf 14832853197) (lf 14832853197)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 900825487650652224) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954585) (lf 136354877718582) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 1130494776941264932) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177901) (lf 101165002719252) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187975) (lf 125354527146008) (lf 1187975) (lf 1187975)) (node (lf 12416589989) (lf 136354744238144) (lf 12416589989) (lf 12416589989)) (node (lf 13758980293) (lf 138001863475268) (lf 13758980293) (lf 13758980293)) (node (lf 2105581) (lf 882806692772347936) (lf 2105581) (lf 2105581))) (node (node (lf 84022336846697872777953286) (lf 94566456148012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040583343) (lf 16644866154) (lf 16040583343) (lf 16040583343)) (node (lf 14966907031) (lf 828750301493461000) (lf 14966907031) (lf 14966907031)) (node (lf 3244321) (lf 107764488405060) (lf 3244321) (lf 3244321))) (node (node (lf 120409073901723) (lf 131955623886960) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004372998013082) (lf 118756651761676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 105785658228184424664121374) (lf 7010456379322219577356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3539297))) (node (node (node (lf 1237127) (lf 16644735111) (lf 1237127) (lf 1237127)) (node (lf 1335331) (lf 1116998273186922554) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 1130511269750145062) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110620845065368920025317422) (lf 7010483406417541988374) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456909) (lf 837755296490635292) (lf 11879456909) (lf 11879456909)) (node (lf 90068884478223274941366282) (lf 1117012567777820744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1130534362850115672) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 1071944679627227168) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346057) (lf 981879283881033772) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953460911) (lf 16845553686) (lf 12953460911) (lf 12953460911)) (node (lf 16711950553) (lf 747672311913824264) (lf 16711950553) (lf 16711950553)) (node (lf 3457325) (lf 972881980096708670) (lf 3457325) (lf 3457325))) (node (node (lf 121506572230797) (lf 15302295678) (lf 121506572230797) (lf 121506572230797)) (node (lf 105565935583406) (lf 1130514567077117972) (lf 105565935583406) (lf 105565935583406)) (node (lf 17248821471) (lf 7010555458514021908492) (lf 17248821471) (lf 17248821471)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 1008889888475185176) (lf 286731) (lf 286731)) (node (lf 10805829787) (lf 102263037575222) (lf 10805829787) (lf 10805829787)) (node (lf 869299194036617376) (lf 1130494776270176282) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 129757741858980) (lf 6124994653782087483412) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 80999653353768227677749252) (lf 116560313384984) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229436579) (lf 8855419042361449857082) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 1130511270421233712) (lf 14564270279) (lf 14564270279)) (node (lf 17248952497) (lf 7305766419586253045782) (lf 17248952497) (lf 17248952497))) (node (node (lf 7748434236364146507923) (lf 8043681221830785957916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390243469) (lf 125359359688800) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 6124985639985762959368) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 7453376409769309945894) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007061) (lf 981886985428484154) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973625493) (lf 1130496974085505032) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221619118106) (lf 7305793433487435923464) (lf 190221619118106) (lf 190221619118106)) (node (lf 3440961) (lf 972888577166475338) (lf 3440961) (lf 3440961)))) (node (node (node (lf 873787397950718084) (lf 109960223064118) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53330676293661) (lf 16644735030) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 12349341728) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 7969714097152671875092) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828892453707908) (lf 1116998270905221144) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10847144912193109417990) (lf 1117002671636152384) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 1130514569895690302) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905775325369) (lf 7010483408616565243930) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99516339626117) (lf 1117024659453116444) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228243495) (lf 1080983764853407834) (lf 4228243495) (lf 4228243495)) (node (lf 990910679573217428) (lf 7231799291609604079624) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3277079) (lf 882802290967740464) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 109963243241544) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622809) (lf 87970325725196) (lf 16711622809) (lf 16711622809)) (node (lf 15101304989) (lf 1071931485487693832) (lf 15101304989) (lf 15101304989)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 136352327852096) (lf 10000375941) (lf 10000375941)) (node (lf 106113677893777) (lf 136355548889142) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289221) (lf 1130507971080994852) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080994217999302828) (lf 7453376399873705295892) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433735) (lf 1117024659184680984) (lf 1433735) (lf 1433735)) (node (lf 828759099600830600) (lf 1117019164310814784) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 1130525565549002822) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438225983) (lf 101165808025632) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856673923078) (lf 8486340038001930223660) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 35737416605713) (lf 16644866174) (lf 35737416605713) (lf 35737416605713)) (node (lf 999917878626533526) (lf 7969714090555602108424) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3162407) (lf 1071965575314260038) (lf 3162407) (lf 3162407))) (node (node (lf 981886983952629915) (lf 136354073051226) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738356244535) (lf 1130534357749841932) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 7010483400919983849484) (lf 14967070879) (lf 14967070879)) (lf 3457387))) (node (node (node (lf 40133852274697) (lf 119855828156506) (lf 40133852274697) (lf 40133852274697)) (node (lf 11208532131) (lf 8486403096093294919738) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 1130525563401519142) (lf 15503794375) (lf 15503794375)) (node (lf 16108085478) (lf 8781370837496880168982) (lf 16108085478) (lf 16108085478))) (node (node (lf 1187977) (lf 85769020948508) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 8855473093253559795784) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101173961) (lf 138004682096744) (lf 15101173961) (lf 15101173961)) (node (lf 3252619) (lf 7010555471708161441828) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233353) (lf 1035922479409578028) (lf 48930482233353) (lf 48930482233353)) (node (lf 16174686381) (lf 16845684774) (lf 16174686381) (lf 16174686381)) (node (lf 16711884953) (lf 7231916385199915925512) (lf 16711884953) (lf 16711884953)) (node (lf 3244337) (lf 7453376426261984362564) (lf 3244337) (lf 3244337))) (node (node (lf 720662262378037388) (lf 131953475846250) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015844126878) (lf 1130491477466808342) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709890961569) (lf 855785093665898508) (lf 123709890961569) (lf 123709890961569)) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 83571944439832) (lf 548899) (lf 548899)) (node (lf 10671579287) (lf 981890277923356726) (lf 10671579287) (lf 10671579287)) (node (lf 1153027619828400288) (lf 1130507970409906202) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892455) (lf 7305586274501646270484) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 136351522684952) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12148056197) (lf 136354744188986) (lf 12148056197) (lf 12148056197)) (node (lf 13490495625) (lf 1130525564072607792) (lf 13490495625) (lf 13490495625)) (node (lf 2023635) (lf 8191237156723686408214) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657363) (lf 8486484144393913319452) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062946280693907620) (lf 16644866260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728707) (lf 7231790284410349322248) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 972868785957175334) (lf 3162383) (lf 3162383))) (node (node (lf 6789122479188201341064) (lf 981890283963367488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101167217803412) (lf 1130511267736879112) (lf 101167217803412) (lf 101167217803412)) (node (lf 120410684874907) (lf 8781532959386884407304) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 1071978764487688286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 16644104246) (lf 2483101701) (lf 2483101701)) (node (lf 87045020344130017658339344) (lf 119855223881782) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 112713432342723) (lf 1130511269347491872) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243913) (lf 747678908983590932) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 385041) (lf 136353670168600) (lf 385041) (lf 385041)) (node (lf 15503581351) (lf 136353670496320) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 138001460822078) (lf 120410282221763) (lf 120410282221763)) (node (lf 1153058410315055288) (lf 891813891624452122) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6641530511650192507012) (lf 1008905284121002028) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 136354744500320) (lf 11879702695) (lf 11879702695)) (node (lf 14967054535) (lf 675614717875765256) (lf 14967054535) (lf 14967054535)) (node (lf 3162395) (lf 1071953475720249392) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 116561924227148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 172627486793770) (lf 1130496974353940492) (lf 172627486793770) (lf 172627486793770)) (node (lf 8265136760400524181660) (lf 666609717644263436) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244383))) (node (node (node (lf 13221666949) (lf 125357748445256) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454617) (lf 7527136375461634375738) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 1130525563267301412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929871) (lf 8781541973183208931348) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1140957193) (lf 8043555121041219354652) (lf 1140957193) (lf 1140957193)) (node (lf 101166882275464) (lf 105561572851776) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758931085) (lf 1130522267282505802) (lf 13758931085) (lf 13758931085)) (node (lf 17249018097) (lf 7305793446681575456800) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671546515) (lf 8043645201829859950636) (lf 10671546515) (lf 10671546515)) (node (lf 11215908654132681342992) (lf 1117024664419172454) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568218308758) (lf 6272631650169745866760) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3309863) (lf 130854232637544) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 123157382774880) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 1130493676355878932) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818520) (lf 7969732107153134878732) (lf 193520556818520) (lf 193520556818520)) (lf 3342703))) (node (node (node (lf 9740205143287027277830) (lf 16644866183) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11476983971) (lf 900822188511789114) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 138001058709546) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957436235950) (lf 7010510428015306260502) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1204243) (lf 7379535384781250838556) (lf 1204243) (lf 1204243)) (node (lf 102266259734699) (lf 136352864485448) (lf 102266259734699) (lf 102266259734699)) (node (lf 15101173905) (lf 5903588682303826657288) (lf 15101173905) (lf 15101173905)) (node (lf 3318163) (lf 1071957877390688292) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462613) (lf 1080958476085968940) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953460881) (lf 16845881406) (lf 12953460881) (lf 12953460881)) (node (lf 136903762026697) (lf 882806691161735176) (lf 136903762026697) (lf 136903762026697)) (node (lf 3424567) (lf 8781541999571487998020) (lf 3424567) (lf 3424567))) (node (node (lf 990879889489035404) (lf 131953475960944) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 175926223028256) (lf 1130500273559961622) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345441441) (lf 101164465848332) (lf 141302345441441) (lf 141302345441441)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 837764092583575559) (lf 1335429) (lf 1335429)) (node (lf 14966579351) (lf 105560230330422) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1130522264061280282) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7010456383720266088468) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 83571339870232) (lf 95118293049477) (lf 95118293049477)) (node (lf 125905692565637) (lf 1117019163908161594) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 138001998348358) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 8191246163922941165590) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 1117015863359963164) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 16644735082) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 8191020976244990836744) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293455) (lf 792726999885283370) (lf 3293455) (lf 3293455))) (node (node (lf 7969822190145161576584) (lf 105565196730432) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526453) (lf 1130525561388253192) (lf 12953526453) (lf 12953526453)) (node (lf 9224362949183415074970) (lf 891787499989942280) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 981886982408585274) (lf 4630618117) (lf 4630618117)) (node (lf 88521357631641) (lf 16644866102) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907840311491) (lf 1130522264463933472) (lf 125907840311491) (lf 125907840311491)) (node (lf 199018987479114) (lf 792714905257377812) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 647175) (lf 1008889887871205400) (lf 647175) (lf 647175)) (node (lf 11208532105) (lf 981890280339488832) (lf 11208532105) (lf 11208532105)) (node (lf 119860459299010) (lf 1130514570298343492) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056379) (lf 891797395594592282) (lf 2056379) (lf 2056379))) (node (node (lf 7822230220957683957892) (lf 981879282806997036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 1080990369707851878) (lf 12819226795) (lf 12819226795)) (node (lf 14564253847) (lf 7305604282303086018568) (lf 14564253847) (lf 14564253847)) (node (lf 3293467) (lf 999903583229689918) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 123159530864736) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 1130507969470382092) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 828744804203675660) (lf 69825498701855) (lf 69825498701855)) (lf 3408225))) (node (node (node (lf 188423) (lf 136352864723016) (lf 188423) (lf 188423)) (node (lf 8265006124671624773784) (lf 1026926280639512634) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630279) (lf 1130500274633703462) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 1071938082557460500) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473609) (lf 864790094971142172) (lf 3288473609) (lf 3288473609)) (node (lf 58827026571307) (lf 1117004871196311624) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886822541) (lf 1130534361910591562) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952513) (lf 891800694129475616) (lf 17248952513) (lf 17248952513))) (node (node (lf 13745439023113) (lf 1117004869317263404) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124835161333678096) (lf 16644030570) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564368585) (lf 828753600028393480) (lf 14564368585) (lf 14564368585)) (node (lf 3244331) (lf 7969885257028256448574) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888305635348) (lf 126459139489894) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 96114251527134608588390430) (lf 138001058529300) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 193520556769312) (lf 828755799320117260) (lf 193520556769312) (lf 193520556769312)) (lf 3482023))) (node (node (node (lf 7379382255801213173892) (lf 126452897923174) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15235113123) (lf 918836587021303866) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1130512369530224682) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317723713640) (lf 7010528442413815775254) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10134659219) (lf 1116994972638724124) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131685) (lf 136352864649288) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174882961) (lf 828739306377019400) (lf 16174882961) (lf 16174882961)) (node (lf 3383707) (lf 972878685722574886) (lf 3383707) (lf 3383707))) (node (node (lf 119307817394327) (lf 1080958477025542188) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550840499) (lf 16846274670) (lf 12550840499) (lf 12550840499)) (node (lf 123709622395033) (lf 999900281473581064) (lf 123709622395033) (lf 123709622395033)) (node (lf 3473723) (lf 1071964470836527172) (lf 3473723) (lf 3473723))) (node (node (lf 4228128799) (lf 918836583665713206) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 1130512368188047382) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 7453376395475658784780) (lf 15369789635) (lf 15369789635)) (lf 16644104203))))) (node (node (node (node (node (lf 548869) (lf 900803497418096664) (lf 548869) (lf 548869)) (node (lf 4228112407) (lf 1035930175722176566) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 1130534358420930582) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 972854492306014220) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 1116978479695626264) (lf 1155085) (lf 1155085)) (node (lf 12148056227) (lf 116560715825210) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745161) (lf 1130534359763107882) (lf 57730333745161) (lf 57730333745161)) (node (lf 141303419363505) (lf 972878684648833046) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013723795) (lf 864776897476165660) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292645) (lf 136353133084748) (lf 97318390292645) (lf 97318390292645)) (node (lf 131956429389968) (lf 5534689829625983565832) (lf 131956429389968) (lf 131956429389968)) (node (lf 3293449) (lf 7305793449980110340134) (lf 3293449) (lf 3293449))) (node (node (lf 119307817394325) (lf 123157382692918) (lf 119307817394325) (lf 119307817394325)) (node (lf 837768498751226002) (lf 1130491476527284232) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232909840411) (lf 8191210127429340741640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 972886378143219782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 16644472967) (lf 1335443) (lf 1335443)) (node (lf 35736342732825) (lf 112158642372662) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 1130494776672829472) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 7010483405318030360596) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918820095555379332) (lf 837753102030815256) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10846928735012479320070) (lf 1117024661466382394) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829174300739) (lf 138004682702958) (lf 58829174300739) (lf 58829174300739)) (node (lf 16712130791) (lf 999881587628425238) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190661) (lf 1117019161894895644) (lf 99516071190661) (lf 99516071190661)) (node (lf 3154468903) (lf 1035947768177016922) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 6493929528659879837704) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162391) (lf 855785096081817648) (lf 3162391) (lf 3162391))) (node (node (lf 50029725442067) (lf 1008916279774150728) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526425) (lf 1130484879725854732) (lf 12953526425) (lf 12953526425)) (node (lf 14832853149) (lf 972852293282758664) (lf 14832853149) (lf 14832853149)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 1035933476472012864) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454623) (lf 126452293746742) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 1130496975964553252) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676941) (lf 7969849205141493235732) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 8855473066865280729112) (lf 1302673) (lf 1302673)) (node (lf 11879620745) (lf 125357211500608) (lf 11879620745) (lf 11879620745)) (node (lf 14832738507) (lf 1130534361507938372) (lf 14832738507) (lf 14832738507)) (node (lf 2105565) (lf 891813892027105312) (lf 2105565) (lf 2105565))) (node (node (lf 10256524826167014998022) (lf 7084387488397454164012) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 15301853290) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577716375) (lf 7010483398720960593928) (lf 16577716375) (lf 16577716375)) (node (lf 3277089) (lf 972886383511928902) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 16644735156) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126002723126591642) (lf 1130525561656688652) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12913288357382577569822) (lf 7231817308207136849932) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3228009))) (node (node (node (lf 1368199) (lf 1035947770123173978) (lf 1368199) (lf 1368199)) (node (lf 2617548835) (lf 864793391492759610) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 1130512369261789222) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 110621361578709332299202606) (lf 7969714098252183502870) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187981) (lf 864776894657511452) (lf 1187981) (lf 1187981)) (node (lf 90068884532267570048622602) (lf 981894678385999944) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 138003608305758) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 828755800930730020) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 1117012565898772524) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686383) (lf 16845586458) (lf 16174686383) (lf 16174686383)) (node (lf 15101272217) (lf 6494019600652427411464) (lf 15101272217) (lf 15101272217)) (node (lf 3522861) (lf 8781623061066245931070) (lf 3522861) (lf 3522861))) (node (node (lf 88521223348365) (lf 126455917658214) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935583390) (lf 1130525562193559572) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101321377) (lf 7305703363693911605260) (lf 15101321377) (lf 15101321377)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 125354527219736) (lf 548875) (lf 548875)) (node (lf 10805829783) (lf 900825483422728246) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231119024) (lf 1130496975293464602) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 125909249589412) (lf 6493929535256949604372) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 81000833945388945089052676) (lf 125356406407192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148121765) (lf 981886981804605498) (lf 12148121765) (lf 12148121765)) (node (lf 13490512009) (lf 1130512369932877872) (lf 13490512009) (lf 13490512009)) (node (lf 1153054011731837104) (lf 7969849206241004863510) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 8265042150715703230492) (lf 1220629) (lf 1220629)) (node (lf 130304007577741) (lf 136354475966560) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 6493920521460625080328) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 7969885243834116915238) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349897) (lf 136351925567546) (lf 101715631349897) (lf 101715631349897)) (node (lf 101167217918116) (lf 1130500272620437512) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610379350171) (lf 7969876220142187741192) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473729) (lf 1071967769371410506) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 14228185142) (lf 1089541) (lf 1089541)) (node (lf 35736342700049) (lf 14228111414) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 138001058627616) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 8191075026037589147668) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 139275) (lf 864774699795087384) (lf 139275) (lf 139275)) (node (lf 88859811120685952352403462) (lf 900825487046672448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 118760007204926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 141303956054201) (lf 7231844337501482516506) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525670533) (lf 136349911859228) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449468967) (lf 136354072445018) (lf 7449468967) (lf 7449468967)) (node (lf 972894631594852500) (lf 7305586267904576503816) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293463) (lf 7969885249331675054128) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 1080973873812209736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998273120764056) (lf 1130491476795719692) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 14832804045) (lf 828743704692031500) (lf 14832804045) (lf 14832804045)) (lf 3473755))) (node (node (node (lf 11074117765) (lf 105561572507659) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938193) (lf 131949851967542) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 1130511269615927332) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 7969885233938512265236) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 136349643423768) (lf 1433759) (lf 1433759)) (node (lf 101166882275492) (lf 1035933475868033088) (lf 101166882275492) (lf 101166882275492)) (node (lf 130305886871693) (lf 13288407110) (lf 130305886871693) (lf 130305886871693)) (node (lf 210015244632158) (lf 1071957877122252832) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 10256632915856606773254) (lf 837764095804915756) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 62126769446957) (lf 1080990361923174502) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568621060246) (lf 8191075019440519381000) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3211559) (lf 972888582535184458) (lf 3211559) (lf 3211559))) (node (node (lf 981886983818403986) (lf 119858848055386) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738356244527) (lf 1130485979774369812) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269373598) (lf 7231844329804901122060) (lf 123160269373598) (lf 123160269373598)) (lf 3244399))) (node (node (node (lf 9739988966106397196292) (lf 1035951068658057312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11476967587) (lf 900822187169611834) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 137999850209318) (lf 15503777987) (lf 15503777987)) (node (lf 131957436235950) (lf 6272631657866327261206) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879587985) (lf 136349911269404) (lf 11879587985) (lf 11879587985)) (node (lf 102816082649251) (lf 1117019164847685704) (lf 102816082649251) (lf 102816082649251)) (node (lf 16174915785) (lf 5460866824533992112136) (lf 16174915785) (lf 16174915785)) (node (lf 3260675) (lf 7969786163542802956324) (lf 3260675) (lf 3260675))) (node (node (lf 10330573015638421438472) (lf 8855473077860397006892) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106114751766673) (lf 16845717546) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709622493385) (lf 7305703361494888349704) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260721) (lf 7969885260326791331908) (lf 3260721) (lf 3260721))) (node (node (lf 990879889489084564) (lf 16644472938) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581121) (lf 1130493676490096662) (lf 1581121) (lf 1581121)) (node (lf 15101304993) (lf 891813890684928012) (lf 15101304993) (lf 15101304993)) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 1008911876090232886) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1130511268944838682) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 7969669061156398088212) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293082253) (lf 837753097467379736) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369412773) (lf 125356808847418) (lf 15369412773) (lf 15369412773)) (node (lf 119310502109321) (lf 138000521297968) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023603) (lf 882787997316579350) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 981870487788011548) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693907596) (lf 15302557822) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728659) (lf 7305577260705321746440) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 1071947978162110502) (lf 3211535) (lf 3211535))) (node (node (lf 7969714099905612644488) (lf 1008911881727639616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307581975) (lf 1130512367248523272) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 7453376393276635529224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 8456159243) (lf 4630585349) (lf 4630585349)) (node (lf 87046200935750735069642768) (lf 123152416636982) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111478853827) (lf 108862389141536) (lf 117111478853827) (lf 117111478853827)) (node (lf 197919610052710) (lf 7010528441314304147476) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 647185) (lf 981868290106933272) (lf 647185) (lf 647185)) (node (lf 1035923583015338118) (lf 116561118478400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119860459299010) (lf 130854635290686) (lf 119860459299010) (lf 119860459299010)) (node (lf 136905708208312) (lf 7305793443383040573466) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7822122132367603810436) (lf 136351522848812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 136354475098208) (lf 12819243183) (lf 12819243183)) (node (lf 16577716441) (lf 8781325793804024987656) (lf 16577716441) (lf 16577716441)) (node (lf 3195163) (lf 891817192172601406) (lf 3195163) (lf 3195163))) (node (node (lf 87421711769747) (lf 125358017249356) (lf 87421711769747) (lf 87421711769747)) (node (lf 172627486793754) (lf 1130500272888872972) (lf 172627486793754) (lf 172627486793754)) (node (lf 1826911) (lf 6051207673089068548108) (lf 1826911) (lf 1826911)) (lf 3277151))) (node (node (node (lf 13221798021) (lf 1035937874518523976) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454609) (lf 954868686601584698) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 137999715991588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929839) (lf 909808495569223700) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731789) (lf 8486276978811053899804) (lf 2214731789) (lf 2214731789)) (node (lf 101166882259080) (lf 1117024661869035584) (lf 101166882259080) (lf 101166882259080)) (node (lf 14832738445) (lf 1130525565817438282) (lf 14832738445) (lf 14832738445)) (node (lf 17249018081) (lf 8191237162221244547104) (lf 17249018081) (lf 17249018081))) (node (node (lf 711652314142883974) (lf 1026926279699988524) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11216124835161333678124) (lf 1080990362862747750) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (node (lf 3326247) (lf 7305793463174249873470) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 1080987067951743072) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 1130494775867523092) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315872) (lf 738667311682322444) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375473))) (node (node (node (lf 13490004101) (lf 15301927038) (lf 13490004101) (lf 13490004101)) (node (lf 12013854883) (lf 8043699252721969889338) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 104465013653546) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040902830) (lf 7305658333195195957270) (lf 16040902830) (lf 16040902830))) (node (node (lf 1543675923) (lf 7527109337371195686940) (lf 1543675923) (lf 1543675923)) (node (lf 102266125508770) (lf 109959619362888) (lf 102266125508770) (lf 102266125508770)) (node (lf 16174915729) (lf 6051162634893771505672) (lf 16174915729) (lf 16174915729)) (node (lf 3350935) (lf 8191246171619522560036) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507029) (lf 136350985437228) (lf 119307280507029) (lf 119307280507029)) (node (lf 16174817457) (lf 16845946950) (lf 16174817457) (lf 16174817457)) (node (lf 119311307448473) (lf 891813890416492552) (lf 119311307448473) (lf 119311307448473)) (node (lf 3359035) (lf 8191327254005001420868) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 16644472958) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 138001058545686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821409) (lf 8191210129628363997196) (lf 17248821409) (lf 17248821409)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 981879282806915079) (lf 1597573) (lf 1597573)) (node (lf 14966841503) (lf 136352327270454) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1130525562596212762) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 7231817312605183361044) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479093893) (lf 7084387477402337886232) (lf 112710479093893) (lf 112710479093893)) (node (lf 125906229436549) (lf 1035930177333149754) (lf 125906229436549) (lf 125906229436549)) (node (lf 50033081294923) (lf 138002266783818) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 891795196571336726) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 1008892086894460956) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 136355549708400) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 666607518621007880) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326223) (lf 972878685991010346) (lf 3326223) (lf 3326223))) (node (node (lf 7969822190145161560200) (lf 1080969475765698624) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288703129) (lf 9127657480) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956382669815962) (lf 8781541966586139164680) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211591))) (node (node (node (lf 2483200005) (lf 102261695397895) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910173) (lf 15301853238) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182403) (lf 1130525562998865952) (lf 125908377182403) (lf 125908377182403)) (node (lf 199018987479082) (lf 855785094202769428) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 647199) (lf 125354526982168) (lf 647199) (lf 647199)) (node (lf 12416589991) (lf 1026943873228472384) (lf 12416589991) (lf 12416589991)) (node (lf 14631395522) (lf 1130522266879852612) (lf 14631395522) (lf 14631395522)) (node (lf 2105595) (lf 7969741125347505913888) (lf 2105595) (lf 2105595))) (node (node (lf 7822230220957885309060) (lf 125355868733484) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 136354878750822) (lf 16040452267) (lf 16040452267)) (node (lf 16577667223) (lf 693629116385280008) (lf 16577667223) (lf 16577667223)) (node (lf 3473693) (lf 104465953521726) (lf 3473693) (lf 3473693))) (node (node (lf 120407060603027) (lf 15302557876) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 1130511268005314572) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 7305586270103599759372) (lf 69825364451407) (lf 69825364451407)) (lf 3440993))) (node (node (node (lf 319495) (lf 109960223506504) (lf 319495) (lf 319495)) (node (lf 8265006124671624773776) (lf 8486367067296275890234) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630151028807) (lf 12349390886) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324327) (lf 6125039690877872898070) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 900818891990171676) (lf 3288604689) (lf 3288604689)) (node (lf 58827831877675) (lf 125358554284104) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1130525566756962392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248821441) (lf 972865487422292000) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945346069) (lf 125358554054700) (lf 48929945346069) (lf 48929945346069)) (node (lf 11216124835161333661712) (lf 136355549003888) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16711885013) (lf 7231871349203642138632) (lf 16711885013) (lf 16711885013)) (node (lf 3260715) (lf 891817186803892286) (lf 3260715) (lf 3260715))) (node (node (lf 88521223397525) (lf 15302295658) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405487) (lf 104463537258516) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321437) (lf 7010528436916257636364) (lf 15101321437) (lf 15101321437)) (lf 3539313))) (node (node (node (lf 106507) (lf 126452293746699) (lf 106507) (lf 106507)) (node (lf 8338730055520019054755) (lf 981901279482298426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 1130514568553513002) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657386792662138928) (lf 7969786155846221561878) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10403094675) (lf 837755301054070812) (lf 10403094675) (lf 10403094675)) (node (lf 26941055131661) (lf 125358554316876) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079569) (lf 7305541231908302716936) (lf 16175079569) (lf 16175079569)) (node (lf 3178761) (lf 101166210678822) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462601) (lf 136350985601068) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170915) (lf 1130480481410842632) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930329) (lf 101164197412872) (lf 136904298930329) (lf 136904298930329)) (node (lf 3522875) (lf 7969903275824812474438) (lf 3522875) (lf 3522875))) (node (node (lf 6375612447) (lf 116560715268150) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744825) (lf 1130514567211335702) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 7969885229540465754124) (lf 15369789603) (lf 15369789603)) (lf 702645113813434392))))))
set_option maxRecDepth 524288 in
private def p42342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ac066830d19320c7c04186bd07ca0fbc84150ab8592329a853cbcd05c2429484f8c4301ae01fc36090a7190e0c64855821f0436085c6748c07184642bc0b090aca15f017482290572122030c19382b918e142ae17090a5066e1af485550ad858e2e8a855d07907d142a63f38736a14f2f3417090a5213e310c06b9057066e01fc17d86bd0d760c1c17c8c59004e00ac01d908b1846075c046870b0dca1cd485383e9043e086c25f8ce9180e337407d85870361429e1709079214b1b0435e831706360cf485050a38636428613782f88f571f943ce46f18fce1c5a005c1b10e6e1cec37486f10e2e1eac061800b0959427e10886bd066e10041f442e185c2329a16dc0fb00ba020c35e86bb2122030c16d82dd154a06bc54587350b761b943a08236a12303ec02e9090a12f030c8268740a1131af435d81cc85c3419c64386bd05c2018c06580cd17460fa484c83fb1886425c64c42e18d7a422484c82e1193242761fd83e4a1371b9437f806ea1331af410883fd07d10b868338c8705c20bf462c908918860b245d1909780b6037c82b831f010641fc10f821b042e33a46038c23208a058484ac0fb2127030c848c719211f1bb4846c72b028d422e10b9036a1130b848338c8701061af406480cf063a0d0419b8c71193209ac17e82ff18b22f3402780a503a60f941f783fd1886420c1648ba2a107420c0ac816702c22fa4603908781fa055a841c0df20ae017c11a87410e8a1b9437687150e9a1c0c06182a900ea01bc30a845f006e334c7da8cc6a1030a9c83ac72d0fa21d4a830c14500de235639387e50dfd1c8e3f3872285c31af446a82e107c9235635d90610d361a44063821f0436085c1088ce9180e308c07d88d520e941de7ef904b80fa123c2a5481f898212b2170c6bd07da0fbc8338c870d761af483b894b12ca0b8440f90610106032419b8c992096310c1fe8ca6a0ef419c83b8c86a0f30fec6535077a0d60fbc83b90610d76020c83c8ce920fe032418e8341066e31c464c805f210541e6041906b07de41e483b90610d7a0fb482286bb063a0d0419b906918e23264611805f20a6161c06c908119b9421626584baa10312ec2658bcca0f341ac83c8ce9180e017483b90610d760fbc84080c9063a0cdc19e8c99190e020c841d04b1f66310a840d07720ff1af41f65079980e017483b86bd208a41e40428587184641ac1f783ed0d761af40e6906101920c7419b8c992096414c62180d903c22f3283ec72f04d60a9c83dc6f50ea941e62db86bb0d361a4483a50778d761a6c348821f0436085c6748c230b0e41d666e90739fee1552838c7ef0f971fa43e5506f8eaa41b606186f50e3941ae35e83e4a0d31af435d9054a0cf1af4832c33d05e9418e7d98ce8a0c3415c82fcc43194e417635e905b87fa0f9282bc1f70d7a1aec0fc81fb20ad416613582a6a0af301c6119055820a0742829c35520a3030c827c769209b1f9438a504b8d7a1aec06f83550ed21dbc37286f10e2a1d1c061904519d2173c2e8823903a641240e68c2291ab308c6219049208a020436186bb0b0e23540d881f103de1cec02680a90de213043d584ad08361354663504983a607540eb8be9179a411e02680a4a08b1aec27384e32087334c7fb8cdca0831af406580cd07d940fe35e903d818e1f6e06483ec8df31be43ed503b8d861a6c222852aa0730a5c7fa50378d7a1aec0e850358d361a442a843e78d321a4431543e587ce033c1f25033868a19da818c441205f16bc295502d8abe1ad213cc27704f21a92129c25320570dd420a502981e2097a813c6d50d65409636a86b0a04709cc01646fd8dfa1e2237dc7c10df61e441fa50218a16157c80f501b8246406a80fc1310a59407637e878907e91dce1fa839b0f121fb43b9501b86fa0e961d28390a033142c2b085b1024a14b280bc37d02560e4280ac5a50d95404e08581090d49404635e83c3078a0e0c1794605804e00a4302500f8b66026412781f0a01b09f419f82f2a0170cec17947eb8d9e19f43f587ed0fad402630590078d9214aa802c3d50731400e00d802908a94006138826f078d3ffe1e183c704de3ff619e82f29ff71b1c2d4825d04b608442074ff98716040409a4ff7884e12fa7fac39d071d3fce0b880fd02693fc636b86b89fdf0d647f6c74d1fd71f943b443c78d7a0f1a7f4c0690d5611c20c1c06301d2060c03e4fe786fa0e3a7f2c2130b9d09ce13882730d493f8e03484709fc31aa43584fdf80c603c40c88fdd893201f27edc0e9041e05e412c4fd98d261a7c2a74fd78db21ae27eac6a70d6d17662dd85d89fa703a40318191092e01f27e8c5851f663eea7e7c1870b053f3607e813684c70314065825e84bb098c063825c9f9715ec35c4fc98c961b2a7e3c5e70a113f1635e8aa49f870ce433a45538d22153a2a6c5530d2a15327e0c5f70bde1b2a7dfc5e50bbe1b2a7dec0c70b9d3eee5cc858717393ee614b86129f6f153c2a686ab1f693eb62108fac9f6b01a4244841f08e13ece10985e70b9d3ec6031848f08e13ebe03180ed092a01f27d6c4c5096d3eae28a85170d460e3c7d4c29f051a00b27d3c5b30d953e9619f82f49f4716ac365458d894a163227dc4fb01a13e863f687ea9f3f042c0e54f9d8a1e144401646578caa195c0614f9b879a0ed27ccc27506760ada7cbc34f0609) (q (ReplayFast.packedGroup 6 0x1e940578c3920ba3272057c47308cd010e00582e118ba43cc86280af01a6010c10d910b18e643ec887510d883a118a87dc04504d6086c8348c11065e43ec3a787550dd21bd488687a5192a4456878805f210a3244889c545191e444630e90fea1f70cbc02f90faa21f2e3c06d8c2b20ba0b52886d0f10eb61ea48428c910c76161c17284b105f643d626080a8a10b1aec8424043a18a010c5c780db21ea30aa881c1e704b1010e00582e121e6010c88590c501a632240228c5d18e61b0434c8691059218ac64b860d062a186488180a8a2130b7c54d510389963244880c63b1675010e5fa90c501a602bc87982e121e2002c62e832f0d321a4406782170422304461580fb01b62e3c86e82c90c56325c30c8042a1bb1afc35e90dc8087011402f86c10d7a312413382a90e9e1d5437486f50dce1e94880802b082e0be400b8315008602a426a8c8ca2031aec25f8fb11922323c87fc41d08d1431617090f100163174197805f0d7a431406781f7042e304404080c30e321bb43a88c970c320aa4132826b05f231ca862d0f3001631741709109221631cc87f90c5220543fe135832f00be43ec8348c1121e20cbc02f86bb0ea21bb438c80c321fe08148808c2aa2171af485951098d7a02040418c1118e640dc19e9107804e0be2881d0f1065e017c35e80c30e321bb43a883ed067a31cc13590faa1fb0cf417c50f58d7a43d41f250c5a1fe431487bd083185543ce17090f100163174197805f0d7a1aec8528bb720ce01fc63983e521ee43f487980c321fe30ac8818bf5218a08248448c95220b09442e751038d7641a4608820522033ecc64a50ff83f207ec608906917e943f6135832f00be1c64376875121f70aa487cc619192d43de35e83e5176e035c61590f587fa3222879c07f03ee084406180d7185543c635d84e509d243be6488ff7191d41e631d841d0b0e12ca4bec61d08cd002e35e8341001625d60fb83ec817b25bc4be897480170b8483c800b06821af405e90ed84220fb24bec65f12f902f635f86bd21ba0cac04190a520ce0d0435e82bb05860f941f683ef043e086c05e90ed20ae2ebc5d48bb1209a2dfa876cc2b18922e3c8268bf4a0af020c17f80d9001102f635d80bd09ca13ac274905721d73fdc666507980164294833834105c21af483c83eca1d31cac0a250e78d7613ac7d98c82a1cb03d407d908b181d438e60c8ff71835438603780030289434686880c2a1bf1c34869c7e70ed5002e00582bb0d7e1af4869821121bb10541f250d7a1ae030a86dc7e10e552b2e56c8ad10cbe2b2a86cc6c10d7e1a3a86bc72b21ab1f8438c50d3868241fa868c71d06b6433e37a8770a19b433460f820917d5433610082051805432e003846280130c9435d835520a61da4004805d00c21b945f98bfd0eb23fdc17290c98c762ffa863c0810106303a005c3410d7a002c1f650c5982208045fa50c3981e08045f950bfa17e312a860c1e7208d42fe17e8c74a17b1ea425750bb8fca1c9a005c3410dc60b840fb821f0436085c108907901060cac0058c4917de302c6128c5501be13ac84a816118960b0c5c450b983a60754052804d17a9002e17083410dc641e419580830422086c10f81f7001630ac5fa8c9509d6413485c8b8ea12b017484a50b985863222826c05d006a036c0b082db80de030c82686fe80170b841a086e3001641e4134832b0106084410b821b043e07dc360831500ce1af435d86990d220bf416d83e5056e0fbc1aa86290ed23fdc372875905ca18ec5ff805d20ad0b6e35d80b101be0b6c8428c3aa0f3084410b821b043e07dc6398c0f17e6320c61483250102017427580df01861c543728769064a1af41f283ef06ba259633d8c8485b70cac04186bb09ca18ec4b282e50eb61ba438b80c301be30242c38c3e8017009c845802b003a1b041a086e3062a0b8435f86bd0d760acc1f2903f07da0fbc05480a503ee087c10d82110982074c25f841505861a3c00582db17ea2fbc5f58bff18060bf431d858712c90b6e02e90570c760b6c4bc89750cb225b216dc63b09ca1aec16d82fd1816315462b85870cf62cb216dcc2b18222e3c64a816101b60b6a005c00b17e5313e6278b8908f2314282bc32b010632446298c3b19ae0bf406f84eb20a5002e6148c73181e320c63f80df064a020407d84eb0b0e002a371c6bd21710b8636086bd05c21b8c82b834120f20c5485cc27505f142de2448456a16b09a404184d50996331c66e80430836005a858c61508d1427635e909ca0af1b8c17086c10d7a42c40fb90571886427c18a90b3867a0fb2858d0b1193241e635e907907c942c63718c7105c20bec36086bd06920c5419e82f9004e422c6118081216242bc06f8c432132329a858c6bd067a0be4011903f208a034410f8ce8a15f0c8402f86bd214f42ac82946e38dc607dc85382e10616321c041830d19320c7c10f8ce9208a086c603805d0422310c06f80c30e2a1b943b482fb06aa42b635e90ab87de0f92371c6bd0dc6417e1a083ec8dc7429c170830d193242ac5d180dd0616321c638826b00be417c0e990891846013c81f80a7063e020c17d86bd07ca0fbc1aa87690dca135426586e30eb2331c66e82e3006e106c0d28016a0c71aec829904520c5420e0f09088a0bf417c84190ab1745420e85382e10616321c83f834118e2) (ReplayFast.packedGroup 6 0x303c02f861d18fa3fdc2a287cf18fe320c27282050b0e030c38a86e50ed20f941f7835d0cb21944598486981ce089602780a4815f086c83482e100860c9400586bb015e3fdc2a282252216316c6418c0f18fe13ac04287cf00be151464186bd040a21a485347cf80ca034c06f80dd01b230a45c687cf176921a610d85451906161c102808500be41a417d88690186034c06e80d9171a2ed48978915891e445a434c2fb010a017c38b87190dd21bb439b87a90ea20aa40088015207e06c425681d30982022c0558bb4844b086c057854520d20b84021832500160894434863b12e6303448a8c6c92e7020c02f826b218a0b943a787e70eb52456170800b008602bc10d822510d218ec35d86990d22161c440c62b164d21a6041821b0a8a1aec7fb906900ca306c6348cd7040a13ac85780d301be037406c8c3b17322f0c3e7c1790b7b0114247807c844b020c2a286bb1fee41a419282fb05fa0bfc112867b069e0d442de8c1b18d2335c102805f218a13ac8374669a1aa1d422dec6bb09ca18ec44085bd00be245443445bd89ca18ec4408083216616f43768751218a31ba2e0c251082916f635d87190f9e030c33482050b7a07fc2e08c0b1646302455c804f01ce0944052488181062f1c62a8c6d009e017c07380a9218a130426a874f19821ba420d90bc844b15148348325044a139431d86650f9e1bb43a8888118da25b602f90c491031b0435f868f0d76220459690c5122b161c606422585fe0bf417d80830a8a1aec7fb8325178631a46298cd700be431402784eb0e9e1d4437486ed0e6e1c643e7866505be1aec7fb906918360c9407380a50a8a074c66b84eb040a030c0d780df01f230ec8608be4815f086c83482e10086002c36086bf0d321a443198915044a02bc4b6868f12d125b617e82fb010643ec19286bb0cf644641a882df16a62c9c32e80e7210a25b406181ab184125b604190fb0e2e1c6437486ed0f521d448628c6718d2311420e84af009e43d24b4c6bd22122d3a057c225122a020c00590fb043641a41708043064a02bc606826b218a1d3c374875b05ca18ec8428c1a91af194c59540af8d82245416c88d7062a0a4c11280af001643ec34886990c66086c83482e100860c94073908521b244044b48925222e25324b4c67b19b125366348b99218a03747f748d7844a245404180af00161a4434c8633043641a402182e10d7a1aec4b1894d12da25cc31d866301ce42146348c1b035606a485788d701be037488b8fd11875089648a8083001643ec34886990c66086c83482e100860c9436186bd0d76429489381f1225244f417f80d912c6253446b81a9227630346048969044a42ba89ec08317662eac5d790c501be07e4837513b8d7a1aec4b1894d12da25bc46b863b09e606a425d8c1aa2531aec27584e9225a2f0466684bb05fe173c279896ea24f449c064911aa24f1aec34d86911f6644ec2a550b381062ecc5d58bc7224e431248ac00b21f61a4434c8633043641a41708043064a1aec859910b18b631f45c684e901ba44a45da8031221a11f423c8c8118f63eb463f891501e244ea48acbb5181e431c36186bb03e230a40eb91391246129448a513b843641a403286c302fa17cc12d908703e544e60fc81d7226f030c04791318e2a1f943855129a26242cc8858b8d18fa44a423c8c7b226b039c26a913380a202a2898d0b322162e3463e80af043641a436186c1214a0c541499129009e11f423c8c8118f6039c26a845b014e149c28185f303dd42ce10d86bd216602bc00586910d3218cc10d906905c2010c36086bf181e03b488b89650d1e2492897c0450149446635e8a9f0ca62a62492c6bd0d762ca454d81a91249445e03286c3163201f40bc817303dd2c663618045008e07ca057c00b21f61a4434c863305c2010c19284732232429483380af176a316c63e80d909d244345c686c30d821afc34d849509321a3c642852b16314436018912b00e60aa437f80150dca1e7423140af843641a488c90a520ce431c239800b0d221a6431982e100860c9435d80af222e443425d84ef225e0bfc4b7c96d12e6194c4b7512fa1f62ecc5e08b7f218a13a4895511988e6002c34886990c66086c834804305c2446488590c722524214886c3250d7644b488680df01ba2e1c5c28b991fa218ec593512d89ca13a4664510da1f61af435d910d18ce306466490c50c761d4454c8b270dda06ac891510da25a43143aa912b0dea2e643d2910ca25b1af435d8c0d18d218ec20e8a99164e118c0d586f78f4e030c37b871ea2571d343aa86e50dea1bfc3d290caa253002c88590fb05c2010c1928c5b18fa2e3427480dd210a31fc20e84630f3a1e9437286f50dfe1d5403980050551449e3a88205224b1bb4891c7190185442e10d910aa243030c38a87190dca1bb437f87a12197432c039511980161a4434c863305c2010c88b9118a23f1f843d0511d867a31d288dc21b20fd446610d804305c21b0435f86bd092a1a3c88c867b2166321288cc6c10d32182c59e511788e61a4434c8633064a1b0c36086bf0d36125424c868f0a56445c58cc67b1631445e87d8cd1198a31bc2748419218a118c887c7550f721e9287dc05f00c2319a879c2a90163099417c40af81be02c419280af218a309c82e8c60a18b09ac15440af81be02dc05887550dea))) (q (ReplayFast.packedGroup 6 0x25d2884c349015d1bc606186f10eb525a64b4910b1769441635d8ff720b62ff4018910382c201ba87ac6bb18fe3fdc63e50dd8d7612ec82d84c1216700c40474c578fc21d425a7c15d028925be06e80d916fd25a618182ff188d25363a288c78fc21c0a43cc05f22111bd631d8c688ddb1aec27284e90dd331a47fb8c668dcb01748a040bd81ea03ec5a740af8d7a0f9405e800b0dd231a41708043015e1b9488e8c5b01061aec7fb8c6709d21a4434c863321ea2fc437686c10d7e1af41f783fd184e07ec004868f18de0b7c33d861715351b9635d8ff718ce13a45f886bd21ba0f9410890d507de0cf48828c5b20ae436205ec0af05c2010c19286bd0d76017c05e904121ba0f9481f90d5067a1b947fb84bf003e00a420b8421211621e45fe8bfb17e613a430e90c50eaa1bd43d2846308e611e423a8b831802064403e48798d763fdc1f78c75193a304c274820120ae42145dd46e5817a1ba464f40bd80be1bb437480af05c2010c192800b0d821afc34c8691218602f4164868f0c561b945ff8b9919b219ec30c88c702c230ec84c833d18fe25a44a646e585921aec7fb90bd0dca25bc84290a48fdb1fb43bb46e58d763fdc85e911d21660c94372867b22320b7c64246e5a186017c5ab8879118e25a43318b8d18fa2fcc642914302ba11fc6148bd9221a084484c83fd176a032488140bd8dda1ba4021800b05c21b0435f86990d221a3c31580bd18a6315c88e867b0c320c54623896912dd02f634c86c10c1a451c372911d062a02f433d8651190a0bf44b740bd817a0bf463e861d1679447635e86bb22391b96133805f064a1b043e78cd9228a0aa44b7867b0e9a0c54372833d0ed243541ac80df1875451e35d8ff719b219ec30c8b3ca28b0bec17e906718fd44fe078913d8be60982859c0dd01b242145bf4b4fa1163032376c6bd07ca1ba405786bd0d761bb45a78bff223a2fca5a7c6ed0dd202bc021800b05c21af435d8b4f2166316c88ec33d219b0be401584bea167433488e90b2a19b1aec7fb805d064a0ff4859833d097e31f46148029082e13a430e80df03f6422c23487a1218e4492859c6bb1fee1af434d8691215f0fb482ec21f0aa92d3e35e8c7f18d20cf417a82f921aa0bec0138c3b2116037c0fd8c1b07da020410f90af09d6335a376c6e90dda327c05786ed21ba0fbc17080430d7612fc014908b0d763fdc16c90851f6643345a7905b199a13ac82b4b4f85b213a482b8bba8ddb020c37480af0086002c17086c10d7e1aec34c869107fa1a3c3158b4f227a42cc82e81fb19b2037c3768ff709d2334282dc6bb1fee12ec2658bc0969f1aec6348c6f1fee19ec6338617169d249606f80dd170d1ba6021800b05c2416c37489250c7644fc06f906b07fa417289fc2e1124a18ec89f86e920b613940428043064a002c37681f703f608048a282ff20ba0ff436086bf0d321a44347862b15920d3c5a786191792420c6104ac995922b2c32c8ad4a28b09ac35e82e50eb21b943b490ab06a9430e35e83a707c9417636086bf0d321a44347862b21663102376c05f064a1af406187150e321b9437687690ea243141f283ef073a0d7432c89f0924b44fc374905b00be0b84272808500860c9449290672186417461481fb01861c64376875122862e341648c85188e186413382a8a287017c0fd80c30e321bb43a887150dca1bfc0b0806f000a321430c82a8a0bb4174374514181861c64376872b029d430e83380d301be037406c8c29171a2ed410883fd00c6063c022807d01522c162768260924b44fc374905b00be0b842728085015e010c19286c105f642944928315059232145c6867b01ba41440fb81fb2186420c6144925a14a0bec89f905b05c21394042804300161b0435f86bd0d761a64348833d05f24354013908b228242bc06f8c090d1e18ac620867b0c322ca44928b4f094a028c582514183f60804604513fa0b60b842728085015e010c00586bd227e2fcc19e82f505f2435417d802717da422c06f8beb03f242ba89fc63b2279434e8698358a27b1b0435f86990d221a3c3158c05216719ec30c8b4e8dd302bc5fb90dd04221af41f286e90402082435d8c1321663282374c0af21ba435419e86bd0d220f941f78211207e416c17084e5010a010c19286bb0d3631d482b8bbb2106304c07d8fb31942161c37480dd172244ee02291299fbe153a374c05f215e030c17d82fd0e2e312c374804f0e6e02940e981b0a2170bf45d84183808e060a82dc00b20b63182884c03300dd441635d82010412303463690b3a20a422282dc00b0d7a42cc82d8c26a1670b840058043015e2fc402e84e5010a0c9435e80df03f6030c38a86e50ed231bc33d90b2a1ab1af487640afa21602ba3e7cc690c3a3322057c0af00161f3c86a910918d1437e86f8090a24f1f9c3865051a0a20d62884c00b05c21aec7fb910198ce185c63750f581b243668428bb2a1ab0b8405787cf0d76186486a8ff719b1435617090bd8c3a186466850b3a1560d72853c6bb181a306c30e8ff718311f3e10d9069015e002c17087cf181a186461047cf80161f3c5b64b538d76037c7d98c268f9f0b84057861d0f9e2ddc2a28b7a96472f042a28bc68f9f02bc17087cf0c761b0435f86bb0b0e2cc432c868f16591f3e10d9069218e02bc1708043064a002c35e86bb18b6) (q (ReplayFast.packedGroup 6 0x31e418f808301be1aec25f8cad22360d0c631897304d61854172866d0eb619e4869511b991631e418f808301be446c65c514fa0d22fe40fd80df00ba1aec35e916505f2028c18e833f097632e4656808522371394861d0511fd719ec65a4759928241a45fc805d19161aec35e820d03a207348418027005203fc0e98bbd17c201fc06c8039011a1c3438587e70fca1c5c3ac8feb05f20c7419f84bf197232b427280c31f6608246594feb977a01fc6458c79063e0b94135826918c631347e2c2bb1935292e64586bb0d7e1af41f78413041a07440e69083004e03fc0e98bbd17c201fc06c8039011a1c343f3876b06aa0c7418f8a3785f231e24a0c6bf108625e420783a9073a27c488d83d71491210e1f786bd108520ce02186bd182a20cc1f788439146210c7e248338696010c60a89410cde304419186bf0d8225e42078833181e431c5258315181a0b241358b8505ca03743ac8feb06a920ce35f866f008630544bc8413081e0e74419833f184627c435d8a3692f31af44bc4a378d9a3ecc60f483380863054337834b0d7e453c60690c3106628dc209514f8dc6292e60a86c112820c5415d8c1292831af44a0894e906719bc02186bf21860fbc20783a9106528de35d820f0426091c5f58c1f072e292c51985bb146d20ce3378c1100863054191834b229e20cc50e874d0fca1da41aa916381a603428a7d11b008630541eb8b5ca2371af455150c38086305435e90c321db45c47e250c38086228c60a4a1d80be1af482c82a70162303a4bcc8a314c1010e35e83e50cde0d2c0218c1112f202bc8aa86bf0d7a0fbc50e85bc95271d441534a1d981a0c8402f91550d7641fc84c81f7043e30248a38c1f01be3fdc60d808509c6414a4bcc35f22aa1b0437190ed05760c52337c34b0cde010c1a5866f0d7a0f941fd8c128cdf19bc5ba88a306d225064bc83d71281228e45183cd07ae2b52451ca4b07a2287237ec3f30dfa1dda337c6bd1f8a253c1b4836114c219bc549917a8cdf1af41f4821711450d2e33780430cde0d2c8a788a39826427c60491550d7a430c165911b22de228a337c34b229e1a6436086bd22c619bc60951639f8a1af45498a0922c645dc53051638d7a210435f841106ca0dd410680d095271a6436086bd0cdf0b143068a928697453c7e286bd22ea19bc1a58c8b22c645c64218a60a2c70bec8b28c7320d22fd4645917d0d7e1af42098a09041a458c1cb82bb18b90d2e8be86bd069629841d48aa2869745f47e286bd0696210e1ea8a0886970d341a582fb22ca41a435e8843107e2fe463c917105fa0bfc6318c4d177a09ac164915705d22e4c5f0875d22b205743f0870300dd45f67e286bf0d7a103c530917b941245de1ea8c9a8cdf304c608914f22ea305435e8fc505f61aec35f866f0192033c8bb8c0b05fa0c0c6078bab05ee0cfc00e8c23015202943668c1f0b9e13cc550834f14c245e61288412a2ef453c8ba8c15182219bc35e82fb05760b245c280dd22d2303460a8c1106461af4421883f1f8a303c1a3826b05d21d743ad87e10fce1d443b59059218a0f5430a915b86ba19e4336466f86461af48a78843107e3f1417d82f5181e0bf48ad8c0b170a0aec06e8c0d184209ac174875d0eb61f843f387510ed6416486283d50c2a18641ae8c230cf219ba8bac2fb0d7a419c8aa8043181e304c86190992236456c4518c0922df2fac0b08b84a29f453c8b78b66a2e7326c8b8c2bb057e313417e8c8aa2df010c5ba516da0b632b28b5ccad09ca32e28b2c6bd22c945a613782f6a2cf085c1f6516585ee0bd401380cf206d4586242803700e5453e8a783d7079a458456a516385b210148418969176e0c0462451618d221afc8b086b316b945861d48b5ca29f292c1e89161229e28728b0c6910d7e1acc524515f841a420a8aed0c10829456e16582c918220bf46055069842a41a28abc6bb0d7a455a8acc6bb0d7a00c40198bbd17c2455e07f81e3039d453e1ce89888087455435e8217229e010c1f45155868a454e19b80ae8087085c35e804306ca0fb2021c217008645461a2907ea29f085c35e8349015e0d141f650c181c643028a6c4d50151452e607863b18353eee7dd8b84a2931aec7d9435f86be43b28a3c6990d2245063178676a23b0c7c1908c5aa1db0d2405783450d7e1af483585bda1da10521afd06706921af42de80af068a426488d907f03ee085c10f86770ce6431c33c911d0586189449283e507de0d7c3b687e10e06451c5f98b8317da300c18f805b228241428a3c92500ba450c6148c3f18720c7c2739050a28701748a2831f20a245046668b9d2286339a8a2c05d171a321463e914382c211fc03a514189ce138c5cb91051991447635d86990d222fc462d8c2718da18bc02e831f01be3fdc82884e318d11ba627384e30dd14436070912ea08f03fc8454fef818e411a5d3cfef221a2e9c0ea8baaa21b076c0eb8bd09fdf2f4c60481d9175d16f686185bc92eb037c5d745bda21a018c4ba9109068a426415190670d321a4483f8fef018e036406f8677175e16f43174bd597aa056c5f7510d92ea44241a2909920ce24947f7c34506420a8c02f86990d2241fc10f86770ce619e410b862f218e11747f7905121ea138c641510b80ca086c0ab4fef868a0c8402f86770ce6185433c8fef218925d688483450d7a) (ReplayFast.packedGroup 6 0xca461791cd81b6030a8e5d1810d7e1b0433c868f0c4a31f46478c3919560ca406e91c987e20d72865c21920d21aec348869b20e542c606780cb00b61aec86590b1189e09b415d82b7193e18547fb84bf1946327420b847f08c5313e02d806b0d76314c7fb84bf18a2105c2108c4f08c146ce8c08c750576311a858c05b042e432c85891810d76472463f90f5097e46cc64250b1819e032c35d8cad1fee12fc655802b082e42c415b51c98106432c415820d03ee016c35d8329209a30ec7fb84bf188230e48d9c41708fe1182865d18110560684021820d042e07dc04290cb0c7631e4614833118ea0aec8bfd04d188d432e02d90cb22fe185487f91b10c4a314415d8c9ca363316415d8ca6a2ff033c06582b70cee09b462c50cb810a4604415820d042e07dc067917f0cee02148c0805b0c2a43fc3128cab1872432c63e517f9972310c64390cb86524132415c0b90342010c1068219042e41a40fb805b17e22fb45fc8c032302036c8d88bf301060ca406187150e321f943f086ff0f42432c5ff863b1056301a865c0cf0196016c35d8ff7097e2ff4015841708420adc5fd8615149f11e4231482b819e016c33b86250c2a2ff4602847f219502e61068219042e41a40fb80cf00b602e45278bed17f2300c06d832d236220ac8d980c30e321f843a880b1819e1af482c82a701622fca415d069042e293c5fc832d041a2fb406d80b90342010c02d86bf08262fd41f8882b21a5293e106806b149e45fc8dec0db124a30aa8bfc0b9041a086483481f700b61aec35e91bd065a470c8bd816117a630fc8ab80ff175e073c03f81d3238e1d543dc917ea38f033c35e9059054e47160588c28a387016c87087b90eaa0a9c008800520c1293e05c820d043207dc067805b0d7a46f419691c3149e30fc0b090e10f721d5482c82a70162320a870c05b0e0e1cbc87051c3a37a0cb405c820d03ee033c02d80db01aa2ebc8ab919d17a630a40ae80f720b241d40a24a4fa37a0cb405c81f7019e016c52787d10e361d4c15382ad001a18540618677238313ac8224a4fa37a0cb405c81a1008608340fb80cf00b646d48e0883723860db43398a4f1886194432b86698cd20ab28e1c6bd141a45944a282df1851470610680cf0d9a46fe3bb8c42a37b02e410b820d03ee016c8ac8c3301b6058403786ff0fca1c9c0a651bb8d761af451a83d1140146de61d8ff7187146d639681f700b605840a651af81860f7438d87d10f0920ee0fb805b0d761af40b08145046a03d48d740b981720684021820d042e41a402d86bf0d7a2fb45fc80db065a46d420991ab07e2434c41d83d7109d434e834820d17da085c5fc83f10432300c8d881f7019e1af406190530e2a0bec3f291650ed22fcc1ae82df0cf2434c53351b5a0d2086460191b1042e2fe4196820d17da036c0d0804303ee033c02d86bb0d7a46cc06187150fca1c2c8da8ba9006246dc8bd8bcf01fe073c0e9808f011a130417d84bb22ca2ffc5f9863b23731ddc60351b7a0d246d45d480310432300c8d8821717f20cb41068bed01b607dc02d80cf23660b6a84dd09b0e2946d68348219180646c410b8bf9065a08345f680db03ee016c06791b301861c543f286ff22ae2f3c019816700dd46ce041807f17e646745d451b18d76138c2738bff1fee2ff205cc20d042e033c02d86bb0d7a0e5c8ac8c3301b6058403786ff0e021f943f387150e4e1c348d680b906420c9c6458c7922ca467417c82fb177a009c04691af83a6073a8d6c217041a30cc0b081f700b646b45f080f7028d46b610b820d1866036c10c8cb303ee016c35d86bd22ae03fc5de81cf00fe074c06184e309ce437465651ab99160e5c5fa51a98d7a0cdc8b351a781f6080404183b3072e06bc8c390db0e711d8638e82e30f721d828d2c6bd1892428463951a3a346308a8c9c26f2325468e1d98c868f331f843cc51a184de0c5a8cfc33318b5442e07e910a8f4f1e1c3d3519d8d7a0c2417a5131a262030a8afc0db01aa309c8af8bb2a33703e407b8c0d20d22fc28cccc730766322a8cbc4391f5146560e981d722ea2eea8c9c6bd060e0bda8bdc15d22f546464a6823490672504419518f94860f5c5ab518d876606ba8c5c05b01aa02340389189918e1c3a8c3c0fb0289300660080c2a30b08340fa518386660be28c0c6bd067545fe38e87130186138c27390dd18751fa63f787798fd21de28bec05b01b607ec11a814521b61d128bdc16717d945de3dc8712a2eb03941868224867709d419d82f8a2e311e460b514f8ec2005c88dc7b90de5434e83482190ce6300c3668c06a18715540be854aa12f006c02281f5039d407684b823898031f4438d494192822fb40b68b82928305940b18b869067300461e816117351eb635f817502e210423bbc6890ce51d663f487ac8dc740743bb466f982a41a45fc434ba13e4292021c6bb0d7a0d2c3378043106641a44a08c8b17f201743ac8c3301be07ec86980cf043232cc8618c7905f21b8c0158c63097e0c84656808509c6414433c86731fd73fac65c50c381be020c18f90c3197219cc33b86790c2a41444b984e718c6189465550c389d6430a869d06912822fe43ac8c3303f6017464586c30d761af40e881cd004e008401480ff03ea453c869911aa2df12fc65650c3863e020c06f90c2a237039c06850d39916)))) (q (q (ReplayFast.packedGroup 6 0xbc0188037177a440c6544a37819e1af4132826b146d42ce11181410172088423990b3195211e42418cab0a6a32c2859c0b9182a03ec040816101b607dc063805b028e1c9c3f2870b0e82457c11b85d10a06130426a90b31779457e06381d503ae2f845de804d2207135405350e981721af41f28397182a03ec0b080db03ee016c0e990e9046e423e8478744a1d31b0c11180b903e21af41f28397182a03ec0a0822102c207dc063805b0ba2051c39387e50dfe43a4239915f196214d465584792205457e23985d1018e120c881c50309aa32a2874c16101b6016c03a42ab87de1af405d83e502c202e40fb805b181a318c04080fb079a0f5463088a70556074c232c1af05bb423c39c42ab8172303406386bd11fe07540eb822d17ae2ecc548804d031a029c63584d509da31942418a748177058406d80b903ee016c05d82ab181a02048c387270e5a1f943e886ff0e360b740618465188a254e01a806e88cb036c063805b00de00bc0188bb322ea029462e830b22390f3e018895285bb033c35d86990d221bb43748c7118da19dc10f8c632376210c2548c691fee18ba155c16101b602e40fb90d705ba30441558c0b23260f3c60742ab82c2036c05c81f7019e016c13391c321c20cbc3dc8c230eaa0aaa16ec1f721ae0b740b080db00b6461c39387e50dfe11945db803100dd435e0b080db0642470a232c05b02c207dc8c3872d0fa21d4c39387e50dfe036c0678465238601bc1978005006a20ac155c2ab20c3185433b495383ae0232415cc8723263162232c16103ee036c1e7c327238502ee05d86c3044602e40f882dd80b605840fb82dd230e1c9c3f286ff0e5a1f443a9816101b607dc067805b238601bc1908327065e001401a91a50556467430a8677190d0b760b080db017207dc06791c306420c9c608919d181d02ee3618223017207c40e9816101b607dc02d8c0d010203ec8c3872d0e561f443f0871b0e7206bc0d880bb210a31a205dc08103ee161c636821f18c6210c1e784a9018502e60fb80cf0d761af410b8219041a02e441580bb05ba457c6318c6d184e432c8818c5b22ca0be417d80270056073c25f81d318d2021423283f118ba46d48ce87d117661c44046446582c2432c8af823522fa1d1c8cd87d117ae1c448ab808d17650b761068219042e41a406786bb0d7e1b048c0846520c20b7427184eb09ce411487a86770ce618946688c391956332434484bb20b642142628413062e323c2778cbb07e20bfc2428952a0c31aec348869b0106021441dd07318fd0b768c080bb1056083410c821720d207dc02d82dd18f230a406d816120c2030c38c883b0fc2000c8745061a302033c348869b0662462c643483b905608348c08c2902c2036c84d42dd9056083410b906903ee016c35d86bd10760b748bd8161185e30cc8a18bd3065200c407f80c3039e1c540e987e50e16023417f91ac85bb20ec05d882b042e07dc02d82dd000645640a2832921ad0b7641d80bb105607dc02d86bb0d7a0b740e780f520c120ee106806b01b6249406a883b18550b76106806b05ba46f410b82dd23a207dc8e9c05b05b54746194831f19150b7610c821720d207dc067805b0d221a6c16e883b2136030c194832b1972462e33b86250aa9426e02d909aa2872ebc8ab8bd290770684021820d019e036c5d79085228630ea16ec1d30342010c0fb805b01aa20ec16e82da9077035405d882b03ee016c046870f0fc21cac0a64465a30202ec415820d0432085c0fb805b196630fc64180db01060ca423280c30e2a1c643f287e10e821cac41d83f119420afc64a4465a302086464180831056083461f8161019e1aec35e91cf19ae3fdc25f8ccd0052108427481cf198233a40e9803708f242143398bc70d12462c17f8c94817720ac05c820d0432085c0fb80cf0196016c35d80bb18da32cc61f918101b605846418ca101060ca415d8c55006a413403786ff0fca1e748e78cd71fee12fc666802b082e108415b8cc10c2a11e423251cf819e13842728ccd19d246fe31286768e8733a41e9c63b19ad02ee41580b9041a085c0fb80cf00b61aec35e80bb22be318c61381610dd2432c8818c5b22ca0be417d80270056073c25f81d318d202141e987e70e1a02345d9919d18ba0fc4191905287a71c5c3a180c307a608d2881c0b921961ba4415820d184e058410b8c6322be07dc02d808306520b6a865c03100662ecc8ab8bd6a163016c01b848500e11ba635d86e8817720ac10680cf0d761af48c090b10176138c27584e7208a43d433b86730c4a33246688c39097612fc82d8161098a1a2401480311976323c0e7848505fe074c8c550b19056083410b805b21621e743f286ff219600d48df9103186546fe865803521621e743f286ff230220ac106805b237e30a4881c0db220547361988c86a37f42c43d087e10e3208340fb805b00d6020c19491cf0186036c49291ad857e30aa8a1c63b237d432e85887a10fc21c64106821703ee016c86582bb23663134612808306524732865d0b10f421f8438c9181041a085c0fb8c752196020c8e78c4ca197085c415918118ea42c43d187d10e5a1e843f087190f3a1f9437f870b0342010c106821920d207dc06780cb00d609b415b82b92196327c042863b236219cc3128679239e30cc8d68c8b01b60b748a151cf80b6) (q (ReplayFast.packedGroup 6 0x1da43c183dd0d9a308c339867912aa304406e835c92ab033c3bb473d819e02f41d991a50e7a101432d8a21035216ec4738241142d1cf663a9193189502f635d86bd017a2802112c0b921aa30540008c33017628dc0a080cf236a1cf4122805b22be326c1129057197225548d580dd2389255606786730cee1aec34c86910d7a18bc7fb8cad0b0e296455c836d05ea255416f8c78a0af02e460a8081146e05040fb80cf00b61aec19784eb159246ac8ca82a90eaa1ee438e87a50186466c06a8cad177a161c8ce8ab90c7631e2564c32f00b6037406187150e321f943f087690ea20d7415486790ca218545644225817230540408a3703ee031c067805b0d7a08fc20291ab01ba0c848e28cb909d6414c17d82f518f2415c17e8bbd044a31328e2c321019e19dc33986150cf20aa47f6cfed06b943560678001048a02ec86a906b238a0c84193832f185630a4621906706e219ca8e2c0cf00b61af461783fb185603748dd8c430cee19cc30a867906ba1db43f08751055243148e251bd85f230a28ddc64f015d46d6109821f1865091612283ef20d62dd28d6c47108e601ca8cdc6bb1fee12fc655841709ce11a28cac6191969457e51b80fb03ee016c8af9177a11e0a9a8afc0cf0d7a0c84193832f191631e465c82f506da19ca847c7550f721cbc0a7473d9966435461f424587de02ec0008141017207dc067805b0d821af41e5832d072e46ec42182450b72020450a82210e7a325406e91c302ba2f9c66f8a0d076606a464188f105f20bd40f3826f0635337e0fb80cf0d76337c15687550f721c7406184a90cc6335c6748ff7228d337e0678cde8e7b0f2c0a080b904420e5c19681f7019e016c35e9073141a1cf43dc8755055a337e30a865f0cee33a239ec0fb0102016c397873d230e06bc0ac816503a6337c2f9825ca0e7020419680cf00b61af41d981a919060be417a919d04ca0bec5e382a701aa00c404691770ea928561cb832d14292a4e17d82e2942b084c41bc0fb03ee016c0a7872d0fa21d4c8e345b9983e084c604424590860e5c8dd832d0796050405c86910d7a1a6c2db8221048a16e41e885bb140617cc2a745b9906e16dc0a080b903ee016c35d86910d36153c2aa8ff71836138c2dc80c30dca1c6400887e1152516e635d8ff70172031c06780dd01aa30445d5919d0be612348a585090d12308a122c3cb028202e42db8221237607dc348869b010203ec05e83d1035223c411e8241113a28ec2dc86e50a9e1554036848d144902f607d80810b6e05040fb86910d7a1a6c50685bf0b761b9450182450a9e158c44b806d13f502ee00081410172033c35d86910d36303461390d50426318c63680bb017a0aae35d86bd23760f341ea8a8e81770004613821318da1ba406790d518c602e4606808103ee016c35d86bd017631c433986790556316c17c82f500560bec25f8c690b0e196c1b88c5d01ba0c8c868465b8d761af450a8abd07ae2962155c001184e084c63680cf0282435463180b9181a1aec34886bd0d360ecc15580bd14b10aae0678001184e43546318329017631c43398679042631b4374823f055631742028c60855702e4606808103ee031c02d80dd21a20bec17f82fd1766089462240bb8002309c1098c6d019e050486a8c630d2202e460686bb0d7a1a6c36680bb18b60ecc54780bd8b0e41cc63440bb8002309c1098c6d019e435463186cd06621ba405c8c0d010207dc02d86bb0d7a0be417a802b05f612fc6348587157a31842028c5d01ba414a000c0bb0556000405e909d18c102f615580bb000202f40b080db03ee033c02d86990d2202bc33b8c6f0c5e45ec03a806f216211cc243802f006200cc6328c6b17662f5c26a841f0a4e1152000c16101b6016c00087450fc21c0c395806f02c207dc02d8003028d0006847816101b607dc02d823503a6457c393872d0fca1f4437f87690e361d4c037802f000200140188037232a07dc06380cf06420d541ae80c305520bec33c865b014a19cc5e65195818e2edc8818c8ca2bf07dc06d8161046a074c11d91950d7e1af41f28223211e105410f80b900b6457c6058c1f0ba630740a380f501ee2f44029838d031a04d28cac6bd211e058406d80b9019e016c4a986ff0e061f943f087270eda457c608832106aa0bec17e82f5181d457e0fb909181f6051a847c21f02c2036c05c81f700b642746098ca101f6423c625917b12a5423e05c8c130102058406d81f700b6464c8ca8c75046a4244193874701861f4427184e70e22437464f495380b6254a155c0bb02c2036c05c81f700b60aac84790d722be305464580fb230e45f439381d303ae1f948598bbd0dfe01c48ba80351899457e0fb82ab211e058406d832d2385423e15580b90176058406d81f7019e016c6068c6301f6461c847917d0e562ecc0e981d50fc22f5c3c18fef22be316c194918b87660f62155c0bb05562db28afc2fb00b646741858c5d188a0c8c01a835500de43a6463876ca11f02e460680810176058406d81f7019e016c35e81d7046a11943a383b30fa2316c38882f505f600c4046446581f6020423242ab8172058406d81f700b60e5c60a80fb0556074c847823485570e5c8af40bb8d7a0fbc05d83e505560e5c874915fa16602e460a80fb02c2036c0fb805b22be01c48bdc6ff0fca1c9c0a3515f818e) (ReplayFast.packedGroup 6 0x1aec040904f20ae41bc05e84e309ce46da837c0dd0d1230aa82bc0cf0d7a099413591bca09f02040008749019e091433b86150ce607dc02d86bb0d321a4435e80db0c5e11747fb904f04ca0044002826b05f243d4271858701861c5438b87190e361f943f387e10fa21bfc39b87510f6e01bc0da81b1055a0f5c11485c4a09f19e405e82a909c61d343f286890ed247246484ac981860fc451bd04f06b900063a480cf048a19dc30a80bb041e086c058800103ee016c3378c33146e32cc04080db017a285635d84e309ce32b47fb8caa8e93033c12286730176086c35e8a15065a0c841938c790e92322a50ac0cf048a19cc05d821b0d7a318c194832318b631743a4c36d05e9091605d821b048a0f3e1e7832f0662318a1e7cc71065a32e2122c2450176083c10d80b1017207dc067805b0d7a0f3c6388c23188632e467490450102030c38a87e50e92285464382f905ea099413782fb18b200d41414a158172308c04081f700b6411406187170fce1d6c39b80c70d760ecc13582e305f641240d781b30006161c66e84bb098244e4330d08517990f3e12280bb043602c405c86bb079e31b46598c1f0cc2320c1d98a1509ca13a4527d0eb19ad28563308c8304d602e460f808103ee016c35d80c30e2e1c643f387e10eb61e84174863b19ae3fdc25f8ccd082e108430e884f949e3302330c0b9183e02040fb80cf0196016c35d86bd05f200ac132826f097e315466b803509ca02f406186150c3a1c5466687e520ad0f3e12280bb041e086c0fb805b0d761afc27583cf08261984427808101861c643f087a1142a2b246138c6318d23174366906ea0e70fc455e4ac995921afc10d820f0826033c35d86bd04ca099c51b82f9234a1b346148c7f20df0fc42c38abc959313ac0fb805b0102030c38d87d10f6e1c543f287690d7e086c1078413017a41cc366906f159230ec2c382aaa0e713ac0fb80cf0d7a32b463c8c8b0b0e0bd417d83590cb2171a837c6cd15920fc483182aa9593020427586bb157a2b24831c5871921213e35f80bb0436083c20984eb017207dc06786bd181a30546048c11181e1b341f882f9109e099456446618d7e02ec10d820f079e104c27580b903ee020c3308c0d182a3024608826b07e22b221e7c4eb048a02e40fb805b0d760f3c0218c0d20c6431c607914b018618ec7fb84bf0e32429c60c841708421f8460b87a1149d418e05c81f7019e032c02d86bd05f246740158265175601fc01880c3017a1c5430a861d0fca306482bc6ff23590f3e27582450176083c10d81f700b6020406187190e361f843e887a10f6e198450a83cf18663fb461d43cf89d609140fb805b0102030c38c87e10f42198450a871b0fa21edc38a87e50e1602ec10d80cf0d7a418c36690570b0e31fc17a919d05f60f3c5e150638102033c35e8c7905ea467417d83cf1779415e0fb85c69fdb1b342c385c6942b033c02d86bb0d7a127425f802b082e108417c8c7b18b620dc87a466189d609140fb805b0102030c38c87e10ea21e8438a87e50e1602ec107821b0d7619847fb84bb097e130420b8421210a285482b8fed1782075c86e5057810231945d9803703ae023a7f6c05b180b18748624a1580b6309c61c8c35106f1874527466196ea195e35d86bd0d9a0ecc54783dd8b0e2de2112c6bb0d7a089461943d98c762a2a122c0bb041e086c05880b9019e1aec35e80db01ba03546048c33187e310c6158baf233a4214614822598760ecc31d8587151502f683782a8817700045b240b1800208745f8821f17f2084c5f680cf01620fc442182ab17ea46e405e80b917d6020419680db03ee016c05d87550f721c7438380c3095213a48828bfe81770cb41548619180902c6000821d17e202f405c8beb0102087c5fc832d04262fb406d81f7019e016c35d80b105521854112867717ea301c30e8bfd1fee2ffc27280c30e2a1c5c3f287e70e161d6c05d8bf3076618ec1744225817a02e45f5808117da036c5fc81f700b61afc1a4841312f247146038661159102f606786bd04ca09ac17c8bf28163016c000821d043e2fe405c8beb17e2084c5f680db0162020419681f7019e1afc3aa874d0f721f9438e8769017a46ac209835d12f219e432b8673180d02f610e800104262fb406d80b917d602045f8821f17f20cb40fb805b0eaa1ee438e80c30ea21f843c1875d0e26033c05d8bf304d60ecc1ed82e90cc646e205dc0b9043a2fac040821317da036c06786bd05ea467417d83cf175102c6040832d03ee033c35d86bd01621d543a687510f721f943f0871d0ed21e0c06183d907662fcc17c82f500560bec25f835517fe2fd427291b88003000405d8245044a02f41ee473d83ee423a1eec39707ba03ec19683cb028202e40fb805b142a088441b873d04ce45da66fc6bb09ca13a48db4837879602e435e822119423254202865b20e627e205ec00101760914112839707ba0cb402d80dd143a02f450a883719d128561cb8a1507b920de040832d0d761af441b8c83076628045068cdf141120de0fb80cf0d761af417c82f500560bec25f905309ca335a05ec05b065a0e5c06e8a1d07ba020405c81f7019e20dc05e8fed0d9a13ac8d74fed8d7a418c8d18ab985f60bd250ec0cf0cee19cc30a86791fda0ab21eec32d017207dc06785b9143a1d343a887e50fc2))) (q (ReplayFast.packedGroup 6 0xc5c5d7884f85fe252241dc05b22411bde0048001019e19dc3128615016202e48c090c703ee016c8da883b1852310461c8c3f063e1bda41dc0b1236a002400080cf0cee189430a80b92302431c0fb805b04221d2465a8cab19661bde23f84e70dee119a004c00100162dd441d80012302002c3a480b10172431c0fb805b0d7e1af456a88d90186002438c8c091852104c3f083b314ce29843d0863b109d236627288d88013084c0588001001646043a4883b15aa02e486381f700b6030c38a87e50ed200243668c8319420aec5688c54801302e40009181218e002c3a481f700b6030c38d87d10f0a083c41d83db00122fcc1d98bea801302e40009181218e002c3a481f700b6030c38d87d10f0a20ec1ed87150fca1da437f820f01622b54360800918ea46cc15d8035062a0d54037896902ba43045ec4009817200048c090c703ee0ecc02182df00112b5605c80012302431c0fb805b1886321c1098ce9208a030c38a87e50ed246c4568c2fd06a920ee000918100161d2405880b9218e07dc02d86bb16ea20ec6118c432346083c1098c0719d203ec82280c30e2e1c643f387e10e6e1e840da858719ba3fdc25f8cd3082e10844b2c46108f2331a41dc05b01720004058800b23021d245ba90c703ee1aec421883b0c76236406187190fc21e84427896518363fdc25f8c191577105c210917108c1213e46c805b0d761b3432f884f042630ec7fb84bf1872105c210846308f230d2427c05b0d76335c7fb84bf199a105c210884e91b31aec66f84eb11b125961d980010d761a6436086bd16e62de454b82bb097612fc21e86109077431c0fb86bb0d221a6c6148c0f21ce083c10980c319061c6c3e887b71fda20ea46cc4e90426293a383cff719ad1c0e000918118f202e4863805b0d7600d4134801705ca105c32ec63b22dd02c600080cf016219cc00587030cba0fc47f5465d81620004067867300161afc11184130e061c1c8c087490172431c0fb805b0d761b0435e88d90cba308c64391a3146e2964530831720a612a48428cdc8cbb02e40009181218e07dc02d865c91b302e40009181218e07dc02d8cb90cbb414c32ac6550cba2b52383c0cf0ce63fac1a78979069e033c339800123021af43838a670ca6321c17e91b08e0f033c33980b9000246048d182df12c91c0e35f82230002033c05886730016104c8c080b90d761af4381870715b22aec5318ad105be321c6078c790d9a06b40d483d7190608745f9876b82c245f2383d18107e245cc63c47038002460406780b10ce6002c3a486bf0446104c05c81f700b61b0c360870707e21c0c60a808703ae07c418b88d88e0f431c35e90d115b2298c5688663234632e2381c3f119721c0c27284e922d91c0e05c80012302431c0fb805b20a102c635f86c101621a3a1add12d19a6138466e40bb996608745fc40b1817602e40009181218e07dc067805b0cee18941ad82fb0e0e0c7c17e82ff0e0602c410f8ce7178e1dac84286ff19ae1f948e789478e2a030a381c001128e087462a82bb194102c61ad870705fe0bec00080cf0cee189433c80b92302431c0fb805b0e061dac66880b1179213848428cd88e070d6c38382ff063e000406786770cf2088c05c9181218e07dc02d86ff0e061f943f087150eda030c8e591c909c22ef44add0851959251e0b08bef05762fda3b5c0c700b601d4858806f08fe32ec017914d17811c1e00080cf0cee189405d8679230201ac641821f043a1d2463c8bf3239243a48a2435b8d82000406786770c4a02ec33c80b92302431c0fb805b128e0c5c842835b190631f463f821f09c21d24828435b8d8200048c08947062e421406786770c4a02ec33c80b9218e07dc02d831f0ed6087c383835b07e2306460d84e121a11dae00080cf0cee189405c9181218e07dc02d8ccd19ae1384828435b863e1afc36080012302251c18b9085019e19dc31280bb0cf2088c05c90c703ee016c35d86bd08261c1c1f883b321a20d6c52c8a610eda1dac25487e10fce336466487030eb611fc171800500e5251e00080bb0cf2088c8c086bf0d7a0d7c20987490e0e0fc449dc94712b60f5c49d47078002033c33b862500b632cc65a8cab043a11fc5fc835902c21dc403a87b90e0d28de1f883b3128d02ee1118001230202e406786c30d761b0405d84eb09c6139c86a904521ea19dc3128cc919a212ec8428fad20b613bc0f883171976075c17f848511a502ee33c86bf0d821a3c05c80012302431c0fb805b01761d2406182450e2a1f943b491c91f891d268e8832318f1091606190510e2a1f943b491c918f20bf462640bb8002033c33b86250172460486381f700b641ac1f780bb063e28dc06140bb8002086c8c081f700b601ac5f990e502c245ec8a240b1a302321418f80c30e2a1f943b491c906ba42b465a4001817207dc067805b016202ec10d820f048a19cc33c8749000230346138c6318da1ba404080db01861c543f28769209e472462e504f819e1ddc1224001819e091405d820f0162016c35e8001209e30fc06d8955192a0fc48e2826504d60be4641504f8e92033c12286770c2a02ec10780b903ee016c35d86bd209e302406d90d521c60be40158265097e02f40428c1aa1c7431c607826b0179435635d84e309ce438a827c749019e091433b86150ce602ec10781f700b6) (q (ReplayFast.packedGroup 6 0x31fc39684bf0fa2105c21087a308c211e463d50ab88ca07dc38c87e10e562fec2db821f236a02ee3a180ba97f71c543f287410282002405c81f70d7a088484e8c2f17f641e60b090ab04692fee0a086bb1806161c5ff84bf208a10845fd414188ca2b544aa80b90002460486381f700b6050410d80bb18f232e419580c30e2e1f9c3d4914d20f232b28a6c0b9000246048638ad503ee016c2328955197231e419580c30d7612fc82284211951069622e86910d3606948a6820f042615528a6c703043e1c0c10d906aa28b1c0c10d80090002427456a80b92302431c0fb805b01861c643f0872b185e44163a18bf68e07074c2328ad512aa002405c80012302431c0fb805b18f232e4619832b03aa075c0618be1177a1c5c8ba8fef0fce313417d86e70eb61c0a881c6cd0b8d313e17d8c4ea1d7083c872c21320d5313e05c80012302431c17182e704d2316431d8c4ea173030c38a87e50dfe01ca858c95501721aec89684bf208a108460b50ad898212ea7e2cc2903aa2f625ddc15d028d2dce5f98ba917de3fbc549c26915251d0e02d8161028d119605c80012302431c56a81f700b625545df80c30e361f443db87190fc21cac38a87e50e822eec8968465190e31fc8728c2921d242c438a87e50dfe0024000918100b6074c0ea917517b2311c026803522063f1463d446592aa2eec89680b9000246048638ad503ee016c5df80c30e2e1f9c3ad83b30e860b8c17d84648e87255405c80012302431c56a81f700b62efc06187150fca1bfc004800516e611fc039446588ca25545dd912d076600040048743176311fc5b9c2bf19451d0e05c80012302431c56a81f700b625545df80c30e2e1f9c39b87150fca1bfc00480c7057201cc0018031006a06bc61290b9176111964aa8bbb225a0ecc05c80012302431c56a81f700b62efc06187170fce1ea43ad8737018e083c1098465215a33046018ce919ae106c07d863b035e0b9c25781d305f6130404580ab178d1196109820f12aa2eec89683b3017200048c090c715aa07dc02d8bbf01861c5c3f3873708ca015402890ad18062f9c5e380fb03b206ba232c213041e25545dd912d076602e40009181218e2b540fb805b177e030c38b87e70eb6119413282e9215a1d0a232c213041e42b44aa8bbb225a0ecc0fb80b9000246048638ad500b62efc06187170fce1cdc0658b73005a03d40d781d322061ea43ad846519ae2f1c20e914496e725545dd912d017200048c090c715aa07dc02d8bbf01861c5c3f387a90eb61cdc22e86990d36007c20b843121d644142328b7304262dea5b9cb73043a2dea5b9cb65076602e40009181218e07dc02d80c30e2e1f9c3d4875b0e6e03ec0d781d322062dcc5d78c3b228b18ec173808b095d2dce004800103ee016c0b08b7288cb0ecc004800103ee016c6748213043a310c603816116e611940e99102a20b1174348869b0b6e44141078554a25b00048c080b92243010c8a58c22a20b0f2c0fb80c7220a074c881912103ae0894621512197862f342c384b38c7612ca881c0c7220544161d986c30d7a06cc0d785870022337417186cd05f623fc8a681f0a1d71a6422e8bbb0d3610c400f80b9000246048638ad503ee016c4aa8bbf01861c6c3e887b70e321f8439587150fca1d040638c87181e31fc8728c2921d2135405381d3216342c4873c0b90002460460781f700b6439a874c001230230a405c8c0f03ee016c3618bb503e2075c48c8c8321cf08745f98161230e11941e6823492331aec3668587123143960fb821321633fb46414bbf865247325ddcad512aa02e40009181218e07dc02d86bb097612fc262908509822eec6438c7b066241140614bbb882e2b5405c80012302431c0fb805b0652030c5dd9045182e2efc01890ad2272083c61a50ad8b6e41ae22e904f8d221a6c2aa50458e2a1f9437f805b1fd52eee05c80012302431c56a81f700b60ca406187150fca1bfc5dd821319823fae01b8fc588f201ca5ddc0b9000246048638ad503ee016c19480c30e2a1f943cb8bbb186a00dc23c843297770ca456a80b900024604863805b1776087460f8cc11f8a2f1a5ddc32915aa02e40009181218e016c5dd8bfb17522fac7e2c03722712eee05c80012302431c56a81f700b60ca406187150fca1bfc004816116e6305c01b847900e12dce1d9846503ae0afc5dd4ad592aa11740009181017207dc02d84e909ce0d6c6118c8705c233a48428cb9042608745e683b31886301c0eb8ad182c211924aac955001123d625f8c7e909f42745fb46f783ae23d2004c00916e102c619483b3002600540da84ab05d1002605c80012302431c0fb80cf00b61aec05880090cee19cc30a86250cf21bdc1918ad1041e084c42780c30e321f843d08ad515b243fc66c8469082e12fa56cc47f10752b5605c80012302431c19181f700b6030c38b87e70e6e30646668c7d17fa0ecc07d81b520a2161c17f905b1991213e3608001230202e435d86bd109e30646668c7d19a2138c1d98cc90976416c8428fad09de0bfc18b8cbb090a2522427c6c10002460405c86bb0d7a139c27085b91906339c66b83b308fe12ec84284ef178e0c5c4274ad18dee0c8c06780090ce61b0400086770c4a185405880b92302431c0fb86bb0d7a30246148c4118720ecc23f883b09c230ec25d908509de) (ReplayFast.packedGroup 6 0x6d4331873918861c0c3f081d709421bac5e68a77216a46c245bcc3906b6075c82d47ad83a61c7c4aa80cf000205042e2821f035a087405d80090172460486381f7018e016c35d80c30e2a1c5c3f287e70dfe1cdc3ad87a90f5a22dc7fb8a9301f606d41d98c33195a42cc0b084b3000e01c2549cbf917fe02c425948b799560ecc549471f92aa033c00081410b8a087c0d6821d23022dcc5ee45c5800246042e28955019e05040d682e10656002484e8c748b8b2554000800902822b5405d80b92302431c0fb805b0186171484e821b05c202e40009181218e07dc02d80c30e2e1f9c3d480bb0d761c7c45b8ff71f8a004c07d84b317fd3f1661780b90002460486381f700b6030c38c87e10e56441245bc14119391c7e000918118e9171638d87d10f6e1c5c3f387a90eb61cdc86381f7018e1aec110871f036606c400985c5076632ac65c8ff7096632b22e2c71b0fa21edc38b87e70f5231e463e90f51852320c64384ad0d9a13042e285d10ba6320424685028e3f07dc06386bb03a61c7c3d688b7195630cc7fb81d503ae32b45f08bbd0c76013425884c1014d22de35d86bd07662a4c5478a8b1fee0f4e36683d28f5b310c65c904907660bec0da801105c51c7e35d8c7918523f146418c870d9a17141168229157a1eb445b41818e3e030a05dc1410012000435d80bb042606047fb8b790b0e2dea46ccc030b0e2ffa186cce90b0e1c0a0c0c2bf193902ee0a0800103ee033c35d8181043e087418681ad0176410c16e8ff7237e45ac1d98ad1109e2362568cc0709ca2ffa427c05b15a10b7610e821f028202e40009181218e07dc02d8c3917fa213c07d816105b9410e8c08c7d237e2dca0d6c1ad06520cac65591bf197106b68c08c7918fa46fc5df40bb861a060410e821f028202e40009181218e07dc067805b0d76030c38b87e70e6e1d6c4278ff7237e313c05d81af002203ec17490c9180d02ee0c0830d189e1c643f0872b043e16dc0fb81ad076602ec6194c4f8e321f8439587150fca1d0410f8001230231e48738c28909f2ff463e8cab01f64632186c181043a213c4aa830d11b32364621430d800246040a08b730182069c0d481d3001202e486381f7018e016c0ea81d7061a139482d8bff17ca2f0c8ba8fef18a60bec13482e30eba1f843958742861b075c06081a703521af43819049179a12a424f82fb061a29ec1738c59216a1d745fdc7e10dd52dce87a84e5190d213e0c0821d043e00048c0884f16e62efc8af4b738302087c10e884f0352074c0a08009017200048c090c703ee031c02d86bb01861c5c38c87e70fc21cdc3ad87a90e562f745498ff716e6310c8da8c3b016218ec25782e70982022c17d80ab175d2dce0d381a903a6087400480b90002460486381f703aa075c3a18bcf175245d45b94a9383a630e40ea81d717c62f048ba8fef152631425eec0b90002460486381f700b6030c38c87e10e561c543f287410282002463c90f518522fcc64390e922ea45fa427c1d30282002405c80012302431c0fb80cf237e30e45fe8c7d1956075c1948bc122ea413462841818282002405c80012302431c0fb805b0d7a069456a818104422f74170832b01861c543f28741109e2fec6019079187d2fee00091810282069405c818104422f74170832b00122b5486381f70d76161c6278ff718762fec5ff4c4f828202e40009181218e07dc61c8bfd17f7058484a484f817200048c090c70012050456a81f700b606940c0822117ba0b8419580c30e2e1f9c3ad86bb03a606a45fd884f19992fee0d481d3017200048c090c70012050456a81f700b606940c0822117ba0b8419580c30e321f8439587a10e2e1f9c3ad86bb0b0e2fec7fb8c3b03aa075c5f28bc322ea313c7f74bfb834e07dc61c874317f92f7600480010172088484e8141019e46fc64e4181800200240a08ad52302069405c90c703ee016c35d821b08ca0ecc19480c303021c5c3f387370eb625540d7801105d22f746668ce91fee0f4a5eec0010282002434c86c10d7a161c38186cd0572183454b4ad5819e1aec3bb91c1199a473c383418183a600048c08141034a086c2328329076602e486381f700b61aec06187170e361f9c3e8875b0f0a25540c08ccd19d2213e61f8ff703aa075c66b8be7178e18ec7f782fb05cd0606232832907661aec2c387030d9a0f6c0c08c391fee08920c0c6c30d7e1af40ea822d044e2a4445385f9030205dc5ee47038d76410a232c6bb195632cc7fb85871959069687a85871905050605c80012302431c0fb805b12aa2b540a08c23181e42c419580c2828311944aa800123021aec35e884f034a1c0c5458141043e31e465c914d0f4718ec6564141828241aa381c84f034a050423281f700b61c0c3d1821f236a2b445fc47a3909e050456a8955017200048c090c703ee016c11082e117f6030c19587a301f62fca5fdc703109e2fea381c84f02822b544aa81a70e06087c3d19144909f050487241a5834a05042328ad512aa02e40009181218e07dc02d90ab109e030c8b6906a909f05042328009017200048c090c703ee1c5c3f38737036203ec4278bf8a15706940a0846515aa255405c80012302431c0fb805b035a42ac06187a322db087c8afcc79065632e23d1c001230202e40fb805b0d760884170832b18522fcc64185870e86))))) (q (q (q (ReplayFast.packedGroup 6 0x81404081a10002016c36186bd0d36030c38a87e50dfe3fac3669085012615542a5815702fa05dc0f88ba711fd024e040805b01861c543f2870b0d7612ec26081a901262d8a7f5c05b19a63fac6634fc58172321c7e280d5035933461ee80b923820814040805b0d7641246689181034a2efc0618fad208a31ea824c0010d7a034c06a81ad05f2008c0684cd181720f2c1e786bb07ba4704102808100b61af406187150fca1c2c66890cd1f89410e01880909f8b1b3405c91c1010208141e583cf00b6030c38a87e50e161a4435d83dd1fee1a6431986bd034a316c30e8a9f035206b401890ad011d334604086bb0d7a321c17a82f905f600ac13784bd18b21304265803501222f32662c61919b12f7666e86990d221af431987cf153d1ed635d84bf004a1ed43394a6b81ba138456c40b981722dea3c1c00120fd02e6040820517ba0c7419c8343068a02e42328c8b18c632f465a40b997ba0cfc1a18339063a161c10280b901021aec5bc8ff70976421426284bf082e313c7f6878309e613bc5358cc5197612146684cc588fe11e4662478380b619b430a8fc518ce1e0c6474fc580b6139c8928fc49fdb037406a8bb69f8b016c3d0875108c611e48628c64989f161c102808100b606b487a8c7b01aa00c42738c4e997b0374273861b15b11e0e13586bd0cda185415480bd0ea216fc3f08aa90eba1e0c171834f07b5313e23c90b8907711e441d4bdd8b0e0814040800100b61af45ee86730cee19e434486150f5a2b9c6568c7f19220fa406e831f07de0d743b687710fc21ee43a8871d218a030c63484e7237e3322573c6bb15cd29ae35e8a750b7629aa5eec58700021aec3398ae315cf12fc01287b495c7000433986890f5a2b8c068806700d2451a3d6c6bd05f2008c3d64ae3992231fc1e586bf0d821af407880e71876104c56acbc3062e256e17f8a368f6b1aec42784ba8f5b1b0435e82f505f2034413787ac817302e44ad80cd068a1ed4659495b80021af44ad83ed1965256e35e83b30f6a320c01182f8817306a40d5808100b602e44ad831d06720d1419f822518f2285464580d500620bfc898808c92b7000435d867312b612ec25f84f714df0094068495b8172161c00086bd12ab0fb465648f585fa0d7a05cc5870d761af41d980b90046009406682f911e91ed600086c10d7a0ecc3da8c82909f13dc06840b980021b0435e83b3017206943dac33f05ea0be4137867301a21a243d6c0e706351e8e35e833f05f200ac2e3c6bb097d154e33b84a38c2a02f205cc3b30b0e06a40d580810002016c35d845d09ce02e407880b518fe06b425d80d500620344260808f063a44c205cc4e708ba161c040805b0d7602d463f8c29035a12ec06d8031098244e418e8323017619ca05ac6990d22460419f914080130cfc17c4001819e02e400480dd01aa00046088bab210a1ddc89640018012035406e8001019e1aec35e80b50422084c251905b0aa61c7c2e387a31966335c67483b307b11e8e2e3855300120354251905b016a084435d86bd0f5a2a2c54787b50d9a1e8a3dac7ad03ee02e40009181218e154c05a820f0422171c067800901ba128c38f85c50e721f843958c0701f6334c109805b0d761a4435e869b0a9e051c246806d14d11eb605a8213041e1a4434d854f016a0844067800100120374251871f0b8e0ecc65c80d520b632b431d8bbd1956154c06386bb091a17cc571850309aa32a42428cb48b8f033c000800901ba128c38f9181190e02d41088c790426320c366820f17e603ec63e8553016e07dc02d86bb0d221a6c2a785c7091a1ed457387e100da423238fc673237e1a246474553816a084c10786910d36153c25180b50426033c000800901ba035438f830d0422119482d855319ae1b345e18cc9230206941d980c70d7a12342f98a750a06135465e848519b1154e25180b50426033c000800901ba035438f830d2302069410884650766083c34d85870c7633342a98009042603545e380c70d7a12342f98a6f0a061354660848519cd1c7e0a08672894743ac05a42dda10a2f1a112ccb3177a161c4ad41ad99062ed42c3908518fd05063448bb7192a421483140bb8d1231ca05ac00901ba036c61580b5213a30ba05ac00901b603545d79085187600048c08c290176310c31d86bb0d7a30cc05a83b308362a2c61a84a309aa29ea05ac00901b603545d79085187600048c08c290176310c31d80dd185602d405c90c7186608941d98c3f043a2fb407d8141057230920a0c05b006a09a48a782e88177002406d80cf20de19ca004c0010172033c35d8141001230647fb91bf225900260a08009017200048c090c703ee033c02d80bb05ba083c1088213035a2b5406187170e361f9c3e887370eb61ea43db871f237e1aec38f8ff70f5a171454980fb036a0ecc5ba45c5980e171465c47ad98f243d46418fed190d1c7e5fe8c7d1956171607d83b303690b7605d8141017200048c090c703ee033c02d86bb0d7a171410f821d035a255438f82dd1fee1eb45ee87370fce1c5c0618ad122d60ecc5478a8b109e198c6214bdd836206cc07d83b317f11eb606780010282087c0d680b92302431c0fb805b16e6313c061471f92aa171410e821f0176050405c80012302431c0fb805b0d761af40e9871f0f5a22dc7fb8ad122d603ec1d98a8f1516) (q (ReplayFast.packedGroup 6 0x13a423c8c87210a1ed47d984ed176a07c419c8c290826075c63983f1120102e635d84bf0842105c012802b1fee0f2c02d86bd017246043d182f9079e0ccc06187150e321f943f086ff0f423fac3b5909518cd1dae02d846108d211e430e8c6481731aec00084bf082e127402d90f501721e843f0871901860c743da8bbe806b080c04980010d7602ec3b5803509d20d6c2728b7300d215148c08ad11f661bb41cb8c3b21ae3244198c333189d00d63b583310406024c040805b01861c643f087a10e5600d48c08c7f15ce418663e854517e603ec29a814702ca3202573d181083a02e6000805b0d76173c230847d15cd00d63b580931552418405c809304060cc4040805b01861c643f0872b006a2d9602d8c670a8a2fc407d8535028e059463540358662016c06187190fc21d4439587150fca1da41e586bd20f2033484a85450a6a42ac01a82f705f60d541ac88430ca20ab41cb8b64806b1c643f087510e2a1f9437f805b0056099413782a9054e18541cb847117de11cc01a50ab80b646ac6498bf502ca053284ac7190fc21d4438a87e50ed21bfc198800100b61af4647907f05f60bdc013826504de0a9c628839712a62ff4846c15902ad41fe19886bb06aa0fc47d98c38a0f300043d640b986620204101805b01861c643f087510f42117405c8c690f9e0aa400a84688173020402d80c30e321f843d080010d76107405c85cf08c211f4837c5e118d502e620e805b01861c643f087a10171418e13280bca0c3000435e8cd186660be40118c4f81e60342554c3310102080c02d80c30e321f843d08c7f18b62aa463e854519a12aa602d91108ed7024c05d86bb0d7a321c66e918118e22aa41ad84a90a8a301c7d9884301f60e5c6218a0903521daa554cc87230231c41e583cf0406020402d80c30e321f843d08aa919a615143338c069553000435d841d155211f467285e10b9d2aa602d846090571c643f087510e2a1f9437f8c87230231c41e583cf0002016c35e882b0666099c4a982f9054e05640118027072e055c60340bb8406020402d8c4f23020d0c8df867318fa412455487a10fc21c6406183230175313e00082030dca411462790490a8a14d46608c5b19022fcc0b2904d872e470a824c97d016a31f24bec45d09c225f2822c323065a3172627c0010dca080c040805b01861c643f087a10ea22aa47e28c7d189e0cfc8304fc5840602042a28cc118b633463338bf299830cfc3d64c4f80b61af46338c7d067e43ca554c6bb0002173c02d8aa9083a11a4230861508fa19dc19f8ae78bc23202554c45d12fb02d463f46e586721dda333c0fb072e1b9216ec2dd0102080c33342dd81aa0b72333cce906561aec7fb8ccd09d2016c06187150fca1c2c3338c95210a25945e346678d763fdc5548ce9199a13a4195805b01861c643f087a10cce33a466684e900b625f46364aa98d763fdc66684791f5a330241bc61715311f4e6368ce90d321a4435e8ccd0c660f7630e8a9887b70ccc8ce409381262dea112c7e10f42444205cc61d08d1024e05c800107ba024c41b83db0fa60354112834114de002a3e9c09301720f7441b83db19720cac8e082050102016c35d80c30e2a1f9438587d30016322c4b282248fa70f7441b8667800213c619a8a6e87b7081404083b309e20cd482286bb09e212fc2108417066a0ca416c8ff72382016c36086bd0186334438c871b0e3a1b343f087d10f721e843c287d307b6421418b89511552199c573834f191d2aa635e86c1154a1afc328868f15512b9e02d866708c60d3c23c8c8c89e313c4000806722c513c6194806705b21aec7fb91c10002016c36086bd01861c6c3e88785189e334436683db210a3eb4573831709760344554895109e20d3c6468a7508f2323a668d1c10652016c06187150fca1c2c64c86bb0cc2259617f90ad208500d601a8072906f024c1ee80b919a2259441b80d5044a0cdc822483781720f740498cd112ca1aec25f8421082e0c748e082050102016c06187190fc21e848a980b91972016c2328c63106e32a24b2c6bb097e108420b831d0d223fdc34c863305b24704102808100b61af41e583b3068e259406180d520b619843668a9f0c3a43624b2c6910d3218cc35e89650d9a2a7c552865106ce2aa24b2c7190fc21e848e0805b12ca334a668c3dd00023344537904499a3024c05c8cd10d760f747fb8fc520924704040820519720cac02d80c30e321f843a88c05015e318a824c0af19553f1662783dc94df1aec5374cd181720f74049820501020ecc66886cd0d7a2a9434886bb1fee1a643198a9f0ca22aa40008ae699a3334406a866099a331c413583290d763fdc8e0805b01861c5438b87e50fce1bfc3ad82e3189e32647f582ff08422f3426684bc989f1aec0008a6f81e629bc25f483b8c3633b2049c0010d7a024c41d918120be31e241dc0b9012632e41ee91c1040a020435d8c4f19a20c7419e8333097e11946318c8b0842187406e883b1951334662783dd0d761af48664cb985c232e2627c0b9190e316c19783dd0d7612fc2108c4e81270f7405c91c1040a020402d86bb19a20c7425f84210126460419a81a518f631cc01b847901ba42e2049c3dd0d76334425f802b063a033435e8fc506660bdc0499045a10a3fb2049c2fb01721a4435d83dd1fee12fc21080292382) (ReplayFast.packedGroup 6 0x16c0d184af0e3e32e400584e9191613c4469832508fa07e40b680c30e2a1c643f287e10dfe1e84038800708c11c7e0498001006a02041a1867714e218548a487b520de454464591d1196a29ac65644af834600d4049808100b612bc65c84e916ee1c7c3d087e10e32030c0fc80af11a71aec19544af88ba1aec04980010b9e00d418e84af09c2234c23e8b6309e20d143da48d388ba068c18e84af09c2024c35d80010b9e00d40d086c30d821ddc1a2833f191632b463c90851f6612ec5de831703e230cc27681d705fe234a3bbc45d228d0c7634c8691063a4502257c45d01261aec00085cf006a1a6434884af08fa13c41a2914089e3178465844af88ba020402d84f101861c5438c87e50fc21bfc3d084af08c113c601a80930d7607e48a3834506573ecc61941a388ba024c00080350102016c35e81a309e20cd48a4877719720d6c538832b20de030c5d88954a0df1af40fc83ed18652ec620e805b0e321f843d08bb108c129c68c086bd07da31e23bbc3350eed068e22e803501260204000805b034e32e4274906f16ee1e843f08719018607e40d19149187630cc19b8a6e834700d422e81a7197213a4040800120de016c0498b770f421f8438c80c3034606ac0fc879d0fca1c2c0d086c30d761af424e8a7105ce021c018808f094a23ec7d981f096ef13a422e86bb0002173c02d8b77082e10742e387cf16c6119a837c31d079e03cc820d04101a12dde27486bb0002173c02d846108d211f430e906e95371af488c8a9a8e3f0c941978c5c806b024c00086bb0d7a00d406980db01ba03544a482e707662ddc65f905b1f6630ec61c8c2700d2151438f8bed188641e61cb8ce18c7628225bbc093006a036c06a8b7701ba252417383b301a6000465f908514e132fe033833501a12dde35d8fb3175d29c622e86bb0d321a4435e81a70c663ecc61d8c43184e18ec1ee49498d763ecc61542e78d763ecc61483db175d09a664383db1799069e34c869120f102e639b875b0f5209a201ac0b9006a1aec7fb8b76806b069c04980b9006a0ecc274866105cd21061a187b48cc31aec25f8421004a00042e784bb07660b641e586bf0d821af438f90851f66178427984ed062e104c33086f714e225241a78a528def11f423c8cbe8cc31b0c0d081f10d7a32345db8c2b08f21bda173c6bb012612fc21080010b9e12ec0d086c30d7a331c265866108f23ecc2768c4303e21bda0d3c6bb0126000405c85cf097e108420b84bb09823fdc01a83290406020402d80c30e2a1c643f287e10e161e8439582e7197600dc0d38b6509e2323c82d82ff0121069e05c86bb012612fc2108ff70002173c20b803506520204101805b01861c543f287190fc21e841738cbb006e1c5c3f386e70e1609ac00b81a721b90b9e02d846108fa11e42f08cbe817300d410180930002016c35d80b90b9e17442a982e7199201a42a2853517fe335407d8165028e1c9c3f2874110823ecc61d823b07e2324419a8c4e95430d0c8df484197fe0ca48268c6885cf024c01a80b90aa61aec00085cf0ba20ecc1948203010201ac35e84e5093e12a453d8841215633841ad8a7d0a8a14d4393872d1f6613cc27a87e50fa2310c4198aa101a21d043af833504760b9c1a78c9899c30d0c67050ab8d7a210400090ab0e3e2dcc6388397141142ae1e586bb0d7e1af44218a611f66104a84ac3cb0d761afc35e8c8f1f6630e4209907f87e22982670c4f30ce51c7e19c8c4e8aa71aec00085cf0ba2080c02d845d09c20d6c5b18fb30bc22b8c61d8cd5067205b464883f100ea253411d40b9806a0ca410180930102016c06187170e321f9c3f087370eb61ea439580b90aa609a4664854517fe03ec29a814702ca33522a9c0b9006a0ca4040820300b6030c38c87e10e561c543f287690796024c53e871f16ca154c3338cc90a8a2ffa38fc3430ce619dc38f9149239529f602d8cd316e614d407d814702ca339238fc33506921c7a2a9c6bb012600042e7803506520204101805b01861c643f087510e561c5c3f3875b07660f2c35f86bd16ca09ac17484a50cce2dcc2a98b790cda3ecc279841314fa29541ea905896f3016c25145538672154a5b9ccd30a8a301a333c2030102199a2a9c0010aa6334c5b5c069189d154e02d8552817300d419480810406016c06187170fce1ea43ad8737017209a45bc4b6388fa178466a44af800e01ca134c3b30652080c04080b10c7612bc17482e70982004413482fb035e074c0458b6316d6013c05640b999c202e466e834315c502e601a83290102080c02d80c30e321f843d087170fce1d6c39b809300021aec05880b906862dcc2e74ce1806a0ca4040820300b6030c38c87e10ea2338463490c50c363362670c03506520204101805b01861c643f087a10e2e1f9c3ad87370126000435d80b10b9e118423f847d0bc2338205cc03506520204101805b01861c643f087a10e2e1f9c3ad8737012602c405c5079867245025b9c4610bc22b9e23e8ce48173000402d86bb0b9e1184234847d0c2a19dc2f08ce4806b080c04980810d761af401a849d1fee12ec25f84c10056108405c876b0f460be417b833305f62b9c3818c8f197600dc82d90df20fd2b9e35d8ff709d2331c3308feb006e4624048476b8d7612fc21080010b9e12ec24e83cb03421b0c35f90f518f6))) (q (ReplayFast.packedGroup 6 0x1c6c3e887b70e321f843958035000e31c45b2881e800f024c18e808100b602d41e780c30e2a1f943b4906107a600d435d86bf0d822aa45738615000e2ca459886510d1e2cca594c6bb0d7a197c32c8c511515001e830808100b6030c38a87e50dfe1c0c66980071f6a01cc663848316f92aa604980b520c20f4c01a80010d761afc1a38c8721ea31f424e806915520f6436680d101e2104c8398c2895cf030c38a87e50ed21af405e826505560bdc17d835481270c74040805b016a0f3c06187190fc21d4438b87e70eb61cdc38a87e50dfe418422e809315ce0ecc6318c0519712b9e34886990c6600d404086bb0d7a2a2c54781b503662a2400880f903a6197c1718be91fd60bec17f8055179a29f607380a481271a4405a869908ba18cc1e7831d20c200d4040805b0d761af40498c6318f232e430e8b27017a2cac132865311af0bdc17d9050812700d405a831d0102016c1e780c30e361f443db87190fc21e840498c7116ee207e8818c6c812700d405a831d0102016c1e780c30e2a1f943b4906115ce1a4434c845d0c6600d435d80930c3a235c53840938102016c06187190fc21cac3d09061012633a465e8cec816b0c741e9808100b602d440f91d101861c543f286ff14fa32ac631826b16f23ed46549161196929f6040805b01861c5c3f3875b0e6e418401a86bb0d7a0ecc54781b5036600440e982e305f60bfc17e90b100b6030c38c87e10ea21c543f2876920b22de41ea915a903f0f4c000881f198231e240fc31d016a41841e980350102016c19180c30e2a1f943b48b2921ea316c53e847315ce020402d80c30e2e1f9c3d480350ce619b40648b790a0a005440f431d840607e446988b6816b02d41e991d120c200d4040805b01861c5c3f387370eb60c7463183b3036a06cc00881d305c60bec17f82fd21632ecc4348c44863b1c643f087510e2a1f943b4805b218a185430d866d0cf20d741558cb4816b117483080b5063a31e41018a7d08fe3212856c62b165541861e98b7099970ecc1cb8a0099771aec8774c5187a20d725becce50a7a199c60340078102016c06187170fce1ea439b8035005e001c0018031095a06c45be8bcd0982074c17d80ac96fb020402d80350556414a594c00119812b9e33c82ab06b9235e46b8b2695a31b3430e8b2a94fb020402d80c30e321f843a887170fce1cdc38a87e50ed21bfc01a8c5b18f22d8c03986150006001433681b5054e19e41e6835c94e31aec5998b2d0cbe2ca2534cc8b12aa3262519c0730dfe1f943ce846092ab1aec35e83b30d9a2a3a1e9c95507a5258e02d906087b31aec35e8ccd190633a47fb83b307b2335a16ec035010233a464182dd19ae250620e84b2916f080c1028cb287a7000435e84af07a520ae00083370d7a0fa41fd909f185d19a633480c287a70f4c5ba47079972318c35d86990d221af422e861d0c66219c5938a89165603443298333165231e41b182df12c50f4e01a80010d76080c1e987070b9e068c2e8882b10da3fdc2a2853515a20aac45b86ed072e28d43318a32916f01ac35d8a7d19ca3ecc393894118861f94538486d8d7600042e7803503421b0c1ad84bb210a3eb47d985e109da07c465d88b71996120c486482b8d7600042e7803503421af422e84e906b612ec5378fad0bc213b419986f7234629a2383c6bb0dca470467484e909ca1c1c5d843d384060204000805b07a6068c1e780c30e321f843d0872b01262ddc5b283d30406020402d8001006a068c1e780c30e321f843d0872b01262ddc38a87e50e821bfc35d85cf0ba201ac3338fb30bc220ac2a28bed10660aac11d482b9872332c0b6823712a6074c0eb8c5122ea2f02049c6bb0002173c02d8a7d0bc22b9c04944f186e20bd21e9c03500021aec35e86e507a631b463886cd01e62a3c43680d10766467a1e9c2030102016c37283cf01861c6c3e887b7006a1aec35e84f108ba3fdc4158b7d07662a2c1e98a8e96fb01a40008b7d06630cc46414b7d840600d4881491983ae2462415c2030102016c06187170fce1ea43ad8737006a20ac38180f3076609ac05884ad03660b8c260808b03a60bec0558bcc89e300d400086bb0d321a4435e863317622df430e8867164e2a2459583b30d9a194c64184f1165142ae3cf906f8fce1ea265fc33301a12ec635d86990d221af46668cd30c661b345958a8f166221b432883b3166631f4278c33309e12d8e02d80c30e2a1f9437f8073000a02f2278c6bd05ea0dce1b980d088cf0144053432598b60f6c5d9409388ba11842338417083a171c3e78cdc80e32ef41ed8c78806b0004049803500e2034c06d80dd11a6252419b904080e3000435e84f120be2d8c278918100e200d435d8cab19163fdc550874922d60c925b1c4f112ab000438fc0f3197d13c627889550e3e46ea538c74104751c7e4aa80010e3d2556278864f00e200d435d8cab12aa3fdc8b544f1806a32e42788cb90f070d143c144f1812600d435d80010b9e1b9403885d1010201ac6318cab191613c44698ff70a8a33047d9911d128207e46568bf918f20c9425480fb04d61d0c393872d0fca1f443a0875f046e06a41744955879e0c9238fc6bd095f0cdc1f6432580e2024c01a808100b632ac2a2853517f232c407d820102ca424a0d1c1a706722daa038c0930d7600042e780350102) (q (ReplayFast.packedGroup 6 0x306c3c1861d083a464c2348c0b0f4a099c3dc875505510f4e34886e50d32117431983cf000e000402d86bb00260f4c24e84bf0052105c2109037182e308c60f90a708f213a4366846310fe1e843f08719018603548428baa87a71a44372845d0d360f4c348869908ba18cc00380011846303460f878301e61b3430e833310fa0342105c6c30d761af41054783800e44823b5c007008600046118a6f22951c7e02d8c0717d2154c63846f5840e301c5ff86618c762fca2a9c397169d0f9e834906a87a741a42aa4331865a316a18ec61b1841082e84481d1004203fc10580d085cf00cc134c15d00dd082e07280ef03e9024e3d586fe806b001c00086bb0d7a305463c910703a1004e103820b180641a460f40078002001c0698013006a02bc036c345208100d6009800701b620aa009c00701ba036c01a801300da024c4a48a691929024e000871f00da000401a800701aa004c06986bb0d321a440498bbd19724214656863b166221ac0688367165a196444040c198c632e435d86990d2218cc655861d164d024e03682d9006a001c00980db0d761af41d98a8b012611747fb80c112aa18ec1ec8fb31875030635d8001000e034c35e803500da0ecc41e80db01ba03441b38365151a296434087df0f2a1e4c1fc40938d7a1aec01a806d0766004c5478a8b0d321a443198a890cbe31c441d8cd280e320ec638406d806a001c06e801301b61aec0368949191632646398c9523021b3462e807121f22caa038c00701ba01b40098c7323020f9a036c001000e0354038871f000e035419280db05ce004c1348001006a034c35d86990d2201b45d8806906621b3459880d106ce2ccc32890ac80db1aec34c869108ba1874319886716561b341984013800e0374069803500021aec35f86bd0dca004c64583b3107a03441a18c5d00da323c2588a01081e46ac1d388a102ae14f407e8c9302d62f6a036c6e5000e037400080d31fda1af435d80350026322c1d9883d01a20d0c62e9085192202dc059808100b61afc20e84b11402103c8d583a71142055c03680f508c206d4854879e800f0f4c00380af0f06001e00383d3006a1aec35f86bd012603048e080b5063a0ecc5458a8f0cc633a47d98413188612861f88a58863b001c06091c10d7645ac65c8cb31fee13a443640c18126001c00080c100ce2a841a187b5063a32ac2708cac863b19cc00087b5006a1aec35e83b315c62a2c25080d109ee29da060c093000e02fc060805b00d61aec18e8553142a318c6598cab11a63ecc2a2853517f220cc07d87430e4e1cb43f287d10dfe1d4c03790c5006e185437a455381260ecc35e80350d760f4c35f84b1081e0e744c6431d863a024c00380350342000436186bb09c2139c2a98cb3195a173c4698fb3210a3eb425d85e109da07c45de86f703ae24322a9c00709ce13841e9803507661dac33085528ed70b6435d86c10d7a335c8428317178e196e17f894a863b0f4c6458093000e00d435d86bf063a32ec2718c950b8b3ecc259c41309630aac32d431d800e0f4c27084e71922198464a4093800e0f4c01a86bb0d7e024c8e080b5036613a427282e51f6621b42098cdf1fee02ec65642e58d76293a0d9c6bb0d7e32e46748fb30826310c05dc3f10cb502d68788c988127001c1e98001198231e404990f5093a138c05d8c828127139c4be876b1905004e6608c72800f0f4c00380af0f06001e83083d3006a020402d86bb063a001c8c0874901861c5c3f387370eb61ea404980b50b8a06cc65c8cab1fee32b431d84b30962004c00a84c103620b940e982fb05fe2ef416ec0e7015506ce3a4831d01021aec35e83b3151606d40d9801101f203ec0e982e305f60bfc17e905b05ba2a4c4aa863b07b2151466445c5816a024c18e808100b641841e9800723021d2406187170fce1ea438a87e50e1600d435d85c519722504656908512ca2ef22e2c0b501260c74040805b20c20f4c00391810e92030c38c87e10f421c5c3f3875b0e6e00d435d86bd07662a2c54781b50366004c00880f903a60b8c17d82ff05fa0b7432f846885bb2fa45e68c5900a629f205ac093063a020402d906107a6001c8c0874901861c6c3e887b70e321f843958c79016a321c01a896322060f6205ac007230231e40498c87063a020402d906107a61d24061871b0fa21edc38b87e70f5200d435d86bf0556196c2098fb322060b72049c31d0102016c83083d3000e46043a480c30e2e1f9c3ad87370686024c05a8677154218546558ad9196902d61a18067006a020400083b3036a004417182ff0f6a19dc0688ae30c2a039c5e48aa114d62f02049c343230219dc550861518fa2b646424007863a418401a808100b61aec05a83cf01861c5438b87190fca1f9c3f086ff0ed21cdc3ad87a90ea2024c00385c51956318c65c8ff7195a4314259861508361bd67da8ca88b8b00d41e7831d01021aec35e83b3151606d400882e305fe416c2e286f518e1171618e8081006a0ecc0da800301ea1af435d883d151e000402d90c500de2ca40ac81570b89001e049831d0102016c05a83cf01861c6c3e887b70e2e1f9c3d487150fca1bfc1e9803500021aec0038cab18f23fdc3d68cad01920f9c7da8ca9006e106c03984ad08e6120c2608cb10a0614d42e885c31965001e049831d0102016c05a83cf0186) (ReplayFast.packedGroup 6 0x1bdc01b8a32829700d482286bb00ea3fdc24e800700021af40a58cbb1832319c06e906903a203fc3ce414b806a01d435d80010d7a052c134c1d1036700a425f414ba08a052c24e800700b6308c6088c0d214e13a406e85c70842305c23c8b6322560034154414b8d763fdc003800100b61e8c2e38029084240dc60b8c1118323034607803708f2037403986ff0fca1d3418e90c480eb001c0218075036646043c190690dea01d40d991810f061aec35e800103a203fc01a865d20d2001c02183d3177e052c02d806b0d7e09a43818cc917fe2f9463f803302ba020c84d80c32382198c66b8fb30826337c29a83f1032e22ba134c075036646043c186bb0d7a00040e880ff006a1974834800700860f4c5df805b00d61afc042847104d2030c1ad84e309ca12a45f48ce902ba3ecc29a84131886065c1f888a884d3001c021918108e2016c38a87e50dfe09a431d82e717b109a638a87e50dfe016c1738be88367052c03a8035000e1aec1e783e720d2171401a807502960f3c1f386bb0d7a00040e880ff0cba41a44158075079e00d40a583e7000e010c3308269016a138c27284a9036509a68b280850d761af400081d101fe03d432e906900b6030c38a87190fca1f8437f872b0e3e154c15590cb17e209a45eb42ab810a016c06187190fc21d4438a87e50ed21c2c17d800700860d648298651055602f415684a5000a099c1cb809117de0c2c5d4455380b62fd45ed855318b9198635d86bd0002074407f80f520d21ed43ef43e7800e308c3c18c1118363064606808509ca0f9c10380130a8a2faa1f3c0dd000e010c02d86bd01861c5438c87e50fc21bfc3b4875107ce2fac1cb8669054e194413288d687cf037400380010d7a0f9c01380fd05ee0be45e882fb019221e41aa815902ce05ac1f78c09227a30721f3c069000e016c1f3895300de302c017803704de00b420f8c1687cf0004034908c829701d401a80070086052c8c0878320d2197437a8bbf0f061aec35e800103a203fc07a906908ba0d6c003804300b60f9c04280c30e321f8439584710cc218ec5dd8be88cc3016c5dd8bd888e3198460343e780b631fc5ff8be50106057484943d3992231cc31d8c98829700d403a83cf02961aec000869120d2117434d83d30f5a173a1e9c075006a0f3c1f3814b88ba0d6c00386bb1846306c60683d30c3a02140038c1101ba2b646104075800e000435d86bd00ea052c03383431542306484481d101a203fc3bb414b800e1aec0a5906908e2171610381fd00263ecc5f64471806a052c83480012112197435d86bd03a2008407f883b067e03d4822805b0dd211c462d8bf117ae31a4041815d028e1cb43e8871b0b8a030a238c6bb00021ba42e7803500ea052c834865d0d7a074401080ff00524114419866d0f3a13e423848338d7600043748035029641a4844865d0d7a074401080ff10760cfc07a904500b6185441990c5010609ac3aa8b790f721cbc2e28bff103f0e5c0a745c5806a001c02186bb0d7e12a42e246e9806a052c83480012112197435d86bd03a2008407f883b067e411402d881f18b6432c5f88bd718da020c0ae86e905b5207e01a8075029641a400090890cba1aec35e81d1004203fc41d833f00524114419879d10d620f440f486b8d221a6c2388867891a153a41ec26b0106016c30a8b79218a138c3aa8c0317ce1ee41cb815d21c120ee000877701a11e765fe879d17c51dde361877690672f643ce8bf28297001c5b3407580021b0c35d86bd00ea42240e8802101fe052c1a180d10eef03c407381f48297117403a90690ed600d432e86bb0d7a00040e880ff208a1ddc19f814b105731a440fcbff17ca1e761cb815d23851dae00380010d761a4434d820703fa004c5f685cf0e93178c2a8465d8002036c06e90f71fd9052e20e84e1010a411435d86bd0002074407f80f520d2016c06187150e2e1c643f287e70fc21bfc373872b0ea2052c32e8bf117762f5a32ec6bb0d7a00040e880ff01ea41a402d826b002e00cc5e7839720b1052e35d86bd0002074407f906917b22fcc0a58c5a80eb00d400386bb1822306c191808500ea0d0c33b8615184229ac1e9c1fd00263ecc6044075883a138401a80071822037400086bb07a6173c03a85e1183901d635d800700b611f4230879d0fca1bfc7d9807502da30221e9c007181a02141918013183e32f4610420ba3a21d24639414b82ba21e201ac0070086000435d86bd0dca052c60a8cb903a200a432e814b006a0ccc63c414b8dca00040a59181066a082c3b5414b800e000435d86bd07a6052c7fb87a9897e306401481d082970f4c37283cf000e010c000805b0d761af43d4906903a2082c07a80ff06661f7c40f863b18d22ffc5f2826b072e05740a5872d0fa21d4c66282ae903f41a463f8bf3040e1ed23efc05b180e321c6388207072e41f438f47b58d761af400081d101fe03d483480070086016c04284e50c76316c5ec8bf302ba0e5c0a2872d0fa21c6c06180db01aa30a48418bb48f53001c00086bd18321e0c034833305ea0dac06843d38dca0f3c003800100b61aec35e83d3093a12fc0158029082e40dc6118c0d214e13a423487a50f721d548c1800700b6431460743d38d7600041e985cf08ba1b941e786910d361ea483487ad8bc215423d4c45d06b6001c02d8c23181a)))) (q (q (ReplayFast.packedGroup 6 0xd6e31d90ec865731c4603805f234d0c960d186c30d7e1af40f88b6f07660cac31d8843064a2982195c6bd18e2310c5e68c07072e06960eb88e4829f1a4418686e5017e117401780cf0d321af4110814f05f200ac0d282e58c563ec20d2c0010d762e2c5c18ba31f762e741cb82e4829f06941d9814f07b906966438c5b17e60e5c0d2430d8dca02fc22e802f018e033c35e820f043a0cac247911706b6007402282f906190d6e06380cb063b054c03e430d8d761af41ad83b3061a0f644aa88f9063a310a186c6bd0b0e0c3461f8bc70c76075c47d43dd8d761af45048a010c760c321adcc87176a30a448c8c82865700043618ba31f762e745c38955171a0f6c0f8891916fd02e61cb80fb065a017c13580b8864b0b2c20841a78d761af45048a01094a27f205fc0bf0183000415540bf8d2200bc0d386990c66033c35e80bf18d233743e783e7034e33743e786910d3218cc36186bb041e087466b86cd17ba2cac1d981a918fe24a41ed81f0817f00bc0d383cf0d221a64319835b21f602040fb80cf0d861af40608465042613a419582d923260f6c17a82f903e20bec13283dd09e2319c5f88c27064a311420e80fb03ae00ec06b8017017e0232278c39717fa2fb45d4861d01ae02f21eec3dd220242f41eec6bb0d7a281c51881a911d50cae34886990c661af419583dd18ce316c63783b30c7620da274c6910d3218cc36186bb0d7a31c46038cd3072e33b430d8a071462468c0d483db03e223aa232d04f018300bc0d386bf041e087406082cb082200d425843e797fe0e5c5038a41148e0ecc1e8865318fe286c2788a4287bb0e5c1ee83b317e50cae35e8b6f03570ecc67041a380022e341d983e6805f1af4668802e81831a4434c863300021aec5c58ba3172e3eec5688b9c817f2fec3874071a2620242017c6990d221af401780712242080c10088b7195a318c63c8cb917f2151431d86331956030430e81ab153101c605f8c15040e004c0388bea817f080c10088b717f201c62a281a6805f431c00080bf034644841958071055601d435e83b3005e31a45ff8cdd00be09ac07d8397141a282432f80b9a11e0aba017c3b300ea1aec35e83e701d600bc05c8a8b08e218ec1cb8c7081730ecc1f380eb005e1af4044853508ca31c45f886ed18d618ec05c805d01f6210c3f38c6114c21ca4202814702c6309a232c39705962fda0a7c08907b212c44aa8405194d02262c388d9072e31b2017c3b30d761af44148a01141212a4238863b095603ec638826b0cce053c396872b0fa21f84377875f0e72005c17181af005e022417d81d3014a2f32038c00100e20aae1558b9280e31a440d186990c660cac89080bf0d7a0ecc0388c6917fe33743e78397140d01c619581a322420ecc05f807107ce03ac03186bb0d221afc35e869b0b9e15442f185670ac601f41658047008a2c642088ba711fe105e47283d511e50f7635e839717fa301c23883dc87cf000435e8b8b170641e45d1432b8346448405f807500022e3463c8c5b17e6017c07d8397029e1cb43e88753058e0ca66238267054d069635d8c83034a0b963668a3485570b2c64d426980021aec35e8b8b17062e4c7dd8cca8297018c15540bf84d21b94890832901d6052c05f832b122a3f6a05fc2690dca44840a5854508ba0ca4075806500ea1aec1728cad1866119465c863b01a2123c88b80bf122e075c5de42e58a8a117489090c707ce105c32b82e4882f0ecc2a280eb00ca1aec35e84e50c7620fc54585870172034461f87e70e2e030c06b8bc7091e02fa1f3c3b30a8a117407580650d761af4621830d01a2123c88b80bf11f20c760eb8bcc82970ca407586bb0d221a6c0a5832b063a3ecc2a5432b81d601941b280d082971a4434c8633065203ac03286c30d761af41958cad18c632ac65c87070c3a18ec2c38a99196603440d485cf12462c6488b814b03e10cae34886990c6603ac03283b3065631a46648cdd0c3a2a6c198c36701a10cae1d986910d3218cc35d86bd00e2173c29c832b0c762a6485e910086571a4434c86330d761af46388cd319ca33b423d861b15122a6453684a509da29e2038c3b30d7a01c431d8aa50d9a1f4a038c6910d3218cc6698ce90b0e1aec35e83b312aa01c4544432980021aec34c86910d7a2e2c5c98b9917460ecc31d8a8b1f76151431983dd172d0c760bc82611fb6158c88b42e780022d82155c0eb01a109a60008b8d059631d20a5c4ed06c202a205fc0eb222e0d84897407580ea0ca41938c6280eb0cc463c40358b0e3282008c5870961001e171801104d606d4634858718d9000600391550d7a00041f68007800e000435d86bd00ea30540e8802922de001c03a866f182a1aec35e800103a203fc5f0815d006a19748ac8043010a02fc631918118f2082c31d8cb90296474c10481fb065632ca0a5c4e1154232aa05fc00700ea19bc05f820903f6234c65940bf806a01d4003866f182a1aec35e800103a203fc5f0815d0cba21e437f87e50e4e03d402d814680eb00d400380010d7601d47fb80bf2302082c420814b03fa004c2e7876b20d2179c604414b8d763fdc00380010d7a1ea435d80010d7a09a4003805b1822431c61180dd09d2030c38c87e10f422aec2e340bf8d7601d47fb800700b6052c05980bf0026171c3b58417084241a429c8c171832) (q (ReplayFast.packedGroup 6 0x1af462e8c2b235606945db41b5a08a31cc62d8c2917e6017c1f880df072e28720ccc6c1062e00045c68465171d02c6017830d18da161c1f34007805e411410180810d76001c6348c7f00be09ac1d980b103323ecc0008b99008a06d40bc818f193d05e6074806300fa05e413041b580022e647ef80e900c611720cccc7f19221aec36086bd062e2f0c17f80d912960b8c4a8875b0fce1c5c06185bf1f66335a058cc7f076631a402f80011732018c648864f208a080c35d86bf0d7a104c61d83f101be299c04480e1008a02c42db85cf0ba205e4529807d02b208ec3a287470fc21f443a8876f218a472431a87ea82f31a64348848f09f20b9205fc063017d02c635d86bd14b2299c0008b9900c61b0c35f8cd70b76296c05f85f8811331fc64886c10d7a2b52003c02f0d761a6434886c101623ecc078822b07b2053c0da8063008a001c060818f045d001e02283d9076603c435d8fb3208a080c04086c10d7a161c636805f000e1f9c38b874f0f020664061849501120d3465084a320b1022603183b301e21aec7d982030d7a29848c584a5011229540bc8b0500f912567ef806301e21aec7d9845d8d221afc34d840f031e412a0ccc6bb1f661b0c35e869b09c212a424f8ccd14f6123c26a81830a622a0a003c0810e6e1d6c0cc8006836b03c435d8fb3005e41140008b8b04d23eec13580c102f612c403283b30406020400086990d82055c013801b01ea06d439d87d10ebe0b8c17d82fd01522e2426a839d0c160a820a7c3b3005e411410180810d761b0435e831708ba053c17f80d9129620744a78587095231b4061826b0ec1117600086bb0d7a3eec32d8b7e87b30ecc07886bb1f66000436086bd0d362e3c64a80630b0e03040c782c9062a31244a58301176e0114054807d1fbe40c453f422b81e21aec7d990450406000434c86910d822e346398c5b1906018c02f84e30b0e03040c7822b008a08be03e82c9091e0c5431780a909de19b2115c001171a063c35d8fb3190603c40408bb501b2030c38a87170e361f943f387d10e161cdc3db822b04b617442e1422b81b202040e981b10592000c4b4808c816300bc82282030102000435d86bf0d7a104c0588b8b18b63174613806301da0ecc1f880df1072298452c84a50952161c52a80c318da1c542e787e50ba213b43a08239047607540eb815917ae2ecc026807c81631afc0178413208a080c04086bb0d821af402f830d0b9e17442f081a301ce0f641d9826b045608bc258845d187a125405884a1069a30bc171875d0fc21d4415384a387aa2544164831489431af453084a514aa13542768c3514a6120462040b184d60ecc02f82030102030c33387170e322fb43f387e10a8a1cdc3ad87a1016230e222ec05f0d7a0fc406f8a61094a12a452a84f3094619b2117c5e100021aec35e8b87173624941f88a6114b212942548a550cce13542768b83172a294c2a28475172d08ae017805f061a411435f84130d76173c2e881a307b20ecc07385e100021b045c78c2b1926018c02284b1092a1174250822f045632248d38bf502fe01f416484ed062a02a2250c6bd14c2129452a84d509da32345298481192d125635e84a921d911760008b8f04d60ecc02f82030102030c33387170e322fd43f387e10a8a1cdc3ad87a1191e02c605882e308c20bec2399117225d0f6635d85cf0bc2174435f8413208a1af46398c2919020fc406f84b107b2298425284a914aa3f1426a84ed18fa31ec23a8a5287b3080c04081a904721d1c3e8871b018612a445141a380be080c04086c30d821af418b81f108ba0ecc13581a307b212545d782ff01b2253c17184a90de1125623283b307b21b0c0f886c10d7a0fc406f8a3714c223cc17f8969094a12a45d3804914aa199c26f8ba902e63eba232c0010d7a2e1c4ad8b7e83470ecc00086bd171e30ac5db81d711a20c040d18c4888bb080c04086bb18e62ed461481d701b20fc4195c239120e240c3a384a918010c3602f86bf005e104c822820301021af4186832506560ecc1ee83e70b0e30fc1f880df14c212a406187170fce1cdc3ad800705fa31541648ca087cf1afc25943dd80223252195c0870d7e104c6398c29035a02ea192c6c30d821af418b81f1064a0ecc19583d90b0e30fc4ad8bc687b31aec35e8a5912960fc417f8bae86571aec35e8c2b176e32540eb858711f10c9635d8c73176a30a464181d707e2161c481430d80021aec35e8b8d171e2e1c7dd83b309410b96317866c83470b24644419985f644bc86081d317ce03e40d7414f8d820c5c35d86bd176e2f1c2c3894b12d20b24060c6bf081e12c205fc5670ac601f2017c0010d221af434d802f019e031c0fb80bf182a306c5c28c0d010a017c19686e52242308c8c983db05ea0be42728c0b17560bec00e803b018201c406b85b9181216dc1079128818300045c284c10986305c24a836d0a0902fe06080bf00022e641658c9e817f1b941e780bf005e033c36186990d221af4186814f042606648c983db05f207c401582e50102000435d8b8b17062e8c5c38b8916fe017c1cb84e50076075c06b88ed227212944744199805e053c109869d0d220c3437280bf018e032c36186990d7e1af434d81a3091e0c9402282c700fa18ac0ac82cb1f623ed41c78411005214d42958199027a074c63a83b30656) (ReplayFast.packedGroup 6 0x10c0d584a9017506ae06f81fd010a06ac33c81a68357037c0fe805f1591069e02f86730cda0cfc30a90e2829f012c7d74007800e2dd2058c33f0ced001e35d80b11f66001a05fc1a707a2289a008c6bd07660d6a003c007005e004466e8cd70d9a33746488c690d321a4435f86c1044900460a78007005e004405f81ab18da1a6434886bf0d821a3c3158ce70cf618645658a9b07a22d5a0d5c6990d221afc36081aa80230044674414f800e00bc34c86910d7e1b040a78c691922337466b86cd044b1a3c3158cd90cf618645ab414f8d7e00bc20780b1000e1a6434886c1029e089463681ab8d1e18ac0d54225829e02fc34c86910d7e1b04347862b0356339c33d8619231e2a6a0dac30301b2414a0d5c6bb0b0e1b345388b31034b1944595414f817e0fbc8228203010200045d18ce9031e0b248e0814f179a01140008ba301d2018c03e86910d36123c7ef854a829f316406c8303035502fe64c8c950b0e1b3464c8c5d0d761a6434890f9215902d617e894a8163001c01790450406020435f86bd082602c406780bf18d2324466e8c3b00be0fc406f80b519ae08745ff8979072e27e451083b30cc6194c63f8ab921a102fe05880cf0d7e00bc20980070d7a02fc10e814f05ea2da417d84b1208a080c0408b7107e2037c4bc84a9034a2db20d5cc71034b017c829414f8d7e104c82286bd0182053c6138c2918862fb41cb81aa829f12c4101808107e2037c4bc84a908e20174061871b0fa21e140a7863b0cce316a0a7c20318e2321c1cb918a81631afc0178413000e4114101808100021aec0588b9918d2324466e8c3b00be0fc406f80b519ae053c2e781a50e8e1f4438d876f018619548e4414f992230ec06f80810d861aec5e181f103ae242c48385cf0cc6174480e40b580022e640318c3b19ba080c04086c30d761af48e086cd01862af4533871503521f944858741163207c411c823501c2174c0ac8fdd19a902c635f802f0826001c05880b5017e053c5b490450406020400086bb07e2037c0da8c7117161bb42e781a50e8e1f4438d80c300ba43ec2a28bf0836b037c1f8820301021aec02f81b509ca030c38a87e50e8208940d285ce844b080c04080df00be139406187190fc21e840008667170615148888b96836b017c06f83f10406020400086bb1746173c0d287450e8e1f843e8872b0e36030c2708b7301f6207a0d2c5d101c2011403182390476074c0ac80a709da01f20a7c5b7208a080c04086c30d7607c42e785d1029e309c6218cdf175e017c06c80c30cce1c645f687e10a8a1e848888c38829f080c04083f101be06945d981d7102e053a0d2c2030102017c0a781d7179a139433380c317521c641128b22829f1aec19540bf805e1afc209801116f502d635f8413208a080c00086bb171e317461580b51932017c0088c95029e011407085cf017e06940da854517ea46ac07d9176836b1a4434d8c8f0aa2187488a910f0345069635e826504ce0bdc1858c488347017c154414f80be080c0408bb701ae030c38c87e10f42199c8898bf481731b0435e90a305e902c635f802f0826001c1a380c10292018c05c802f000e1afc20980c10d821af418b8b6f045e02c435f802f0826411435d85cf0ba2068a0a4c0010d7a2e8c5c68b870c760ecc83f40c18d7a0f4c8cc90ec800f00bc36086bd000e0cfc17a82f9004609bc18d80c101c603440178007067e1af417c80c104ca007482286910d36083c10986770c2a44a4107800117162e0c02f82a901f60e5c39e40c1800e1af419f82f904ca00bc0608c69192230ec02f83f101be471466040c18d7e00bc20986c1000e0cfc35e82f505f209bc18d82650046007417d90450d321a4466080c70cee19cc30a8679018208740a4814f0c5e123c03e85350b96056416785030312135405181a5184e31bc6358bd718ca0fc40ea848112010696101805f05521d543a687b90fca1cbc3b4835707e242445f6414f80022e2c5c3892500be0fc48e241498c2a0994011801d208a080c00086990d222e3c62e8bf52356017c07d82af0c5e1d5424787b900fa1cbc0ac81488183031c35f841300460074822820301021a64348822107ba0304317848f063903060008b9d09c600045c58b87124a017c1f89052817303840684007840600bc00380cf0cee18540608c6918fe053c10780b917fd053e63f826b00be324461d83f101be4712060c007019e19dc01786910d36069410782130182053c89d8268829f083c30a904518b62fcc02f80fb072e1cf415640c1805e03040a783d881831b0418b80010d762e346398c5b19062fcc2c38397018224f41648968834b001c06786730cf219dc30a80c7019600bc822820301021a6434886bf0d7a104c058821d096206940da83b304560114317848f00fa056417282e3184e2d4c5f883f1239201745308771095241b2171c3b30406020402f826b218a1d543a887b90fc21c743ae82e905c612a417d80c3225e037c0e991a717d90b96822820318ba2fd48d5805f218a41d48c3422b80021af45c58b8f170e2e0c1f8839713f106d610e81b4834b1afc0178413000e033c33b80b1043a12c430a90450406020436186c10d7a0c5c0f881b507660694115822f984e256c5d9422b80be4314135805f0eaa1d443dc87e10e3a1d7417482e309520bfc4ba80c2834b))) (q (ReplayFast.packedGroup 6 0x27e41aa82df05f6459463f40758342010c83486bb0d3a1b0435e808505ce018c16182c9002602fc106908301d2063c84481d10636074c0ef801b22ca0e4c03e807501ea02544b481ad07de094452580850d76081c0da905309c612a42e78c6d072e24f20dac6990d82183406c8bb3072e24fa0d6c6910d7e09841d7857b0d61025603a86c10636004c04286bb18ba2f6c5db8c4918e646ac01f830104ce0a9c49e8755094a1ee4389809481eb2fc45fa8bef17522f3c4b4826701b200e4046870f0fc21d2c14140bfa0d2004c1738085034202e43378c631866322c65a8c4d03f60c8406f8267017e40dc06782191966285405e86150c3219dc65c40bf84ce0c8404281a1008600a407a80ff17c200fc05f80bd0552129c11540bf8c2a186c7d88caa81731afc209906900260b9c04281a10086411425884a9095612940d58207044a033c06380b91856309c612839720ae471c3aa87b90e3a1bcc06180d9228603dc05f40b9840e411483480130172455c0d680df07e2030c829871505f61f948b2912f0e82074c11040b9836a02e411783f112d2414a117cbb7189231cc180803b00e108968348013208a06ac35d86bd03a203d407f8225184e30945e9839704ce00fc153822b802e446c3aa42258d761af40e880ff2112074c103904520d2004c0d680df07e2030c829871505f61f948b28741044308d40ad8bd505fa2f620d6c01318ba2f6c62491ab04ce42040a441aba0d22fb45fa8bef03fa037c1f8905305f60bf48b28bf2834f0214106908903be074c841906900021aec5c78b8312de2dfc5c0832300ba081c01c81a7011a1c343f387170186138c7d98b9c834f000417d82ff22ca2e320ccd18100c221245fe8aa108e1052607b815b028900460008011057e0b045c840bf807e005a008c00700221aec35e820d03a2009c0a4801b0342010c83486910d3602fc060814d9f6644a205fc2cb017d052635e9182816b02d45fb40c180022e4205fc00117322e3431d86e51745004600082ab000e1a7436186bb0d7e1af400880eb01760b2c163838f017e45941ed833305f20db40139037039e08640fa80c100f6062c2fc8508805f00bc25840bf800e004416586e5058e0f3c07580bf02b2327c83480130342010c2388207016a31840a6872d0fa21d4c82c832882831a4405d90690d3603fc81b82190182062c2a740c180c61b0c34d807d029e04ec24c852a817f02ec03190690d221a6c03e848f0932154205dc0470d861aec35e9096805f12945fb802f016b0e5c630402f817e2842009c05d00be2fc2008c1a1008641a400086bb0d7a2e2c5cc8b871706017c196808503fa0e5c3728ba309ca18ec5c6916523260f6c19982f905f62e245bf802701ae00ec0389037094a086451a86cd1739001e000800700222e141618c128023001c00080130022001c8c086c1005e02ec05a82c3057a0c5464f914907661aec35e8c891942161c4a582fd189502d605d83b3005e004400391810002030405a82bb172102d60008b8f0d761b0435e8b89062a02d2060c0011fa102ee003918100022e341618c74805f001c160802e8113083c068402f80020afc5c840118022001c000801397260b0c64d40118d7e004c20980072302000436086bd00222e646488c3b18fe02241f883b314ce29840178cdd0ca61a3c531402f808a460403386c106862a8433981a7057a0c52008c6bf0026104c00391810d821af401780bb02820af418a80c10022310c62c82fd146d050610186bf0826460410590c70d8231cc6438c2909ca037c1f882bd0d1e321433d884b048902ee00380130d7e104c01782032302082c86380670d820d0c55086730cf202ec0a083b302920b0c15e84b1062a06ac0d681a7033206d461580d9175d06d606f80d7176d069e07680a909de069c03e41ad89c212a484a41ab80c232720d3c0ed0d861a4434d912f03de445c0c585508333030c38a87e50e1606646158c49176e075c01d8301011906664b4905082931b0c35d86c10d7a011c0228b1900962e9c26f88f911f6129447b414198e630a48248c7d01be018456440bb868619cc33c80ed1542080c35f84132302082c86380670d7a0c9404380d1044212c42c381ad028230fc66691cf07660fc406f806114c2434425282fb14aa44bc2779116805f460400086bb0d7a2e345c78b8703320ecc0a483f106862a845308a590ce62e5c2528a55174213bc26a8a5308ee2e52009c007000200bc003800100261b9400382c1017505e62368550817700045d1800123022e3435f82bf08220042017c2c11725004e1608b98800f1aec05d8fb30176001c60d8085005e305460f801318461b346098c23182200045c286990d7e1b04164868f1842183433d8b4a802730540da8c13181a304460f90d5002600045c280e900c6411434c86c1031e0b24605860d034e06ac06c8bab008a01f40bc848f019e451a0d5c26700be02f4828861505fa06ac33b41a798221b0433c81a70ce60d4c1a8833f062a255a0dacc0d1822307c86a8c15002600045c280e900be018c82286910d7e1a6c1f7840f031e0b2460581b51756011483b41ab867e303a05dc007181a017c60d8085005e30548228c1100861afc35e8413181207f41f880df0176448461184e501861c543f2876920a6472417d865120c60bda05dcc15181a) (q (ReplayFast.packedGroup 6 0xf8e10b83bd067a0f8a3e4c3cb05b20a9a3d7c7af068e194c31e47c78ab6158c22a47c385be194c79247c18b66028c0fa47b98bc610523dbcfa10d9d15fe2bf8ff08f6b175c1a687f48f5b0da420a47a987460e423d2c3a91fad1e8e09183908f430a3c1c7479d82560e7c1c8479b8b521b2a3cac5a90a5504fe07f81c8827304fc00d81388f27194c36843a58d2e0e923c3c52b0d3e182a3c2c33d07d51e0e286852a8f0315c43b4477f884e3f8a3bbc6bb0d95116e36a86ca88a7114c00f845a8eeb039c0544771884211523b7c6b10d2618323b5c6a10c211da62d1850d0a591d9e28685308ecb0a6c1c94761889614c23afc6dd06ee1a3a3aec4450eb7142c2974755852e0e523a9c6db0d951d46285852c8e9f112c308474d8dbe0944208474b8bfa182a2eac7bd0ba91d1e22290088e8717fc01647418dba0ddc20a473d8dba1b2a39dc2330bb91cde097853088cb17fc23247358a1a0ab2399c1c10e63144c170437386c60dca396c55b0bf11cae127824101a11c9e09883928e4b0a5c1c7471f8aea409238ec26f05e51c6e27f80d08e330cf41de9166801b017c3d2911f20f6448c00681a28e2f021427283b28caf169415743db81e2195a049c3db0126016a38ac2130e2703c406847118b5a07d2386c045014d19c619c86890ce11c1e10a810503911c0e32584de8def16447cf46f582120df40e44469842a0fc60ba815683fb1a94139846881eb0fc40fe80f48de7081c1cb81448de3144c2d085c905591bbe0ab8539033d1bb62f886ca8dd7084413046e98b621b2a373c33706f5102e20586ca8d9b142c2954491892201f2337c06504360342334c5e704c1199e02980fd071a198e0ba81348cc308740ab408980ca022232ec4c1011d196e346868b0d95195e2f3825e8cab16bc365463387c203422f1c337043e313a2e2c6431f4d053610f814c8b7f04dc09f8101071d16e62ae850b2061167e20c83d88b3b086c032814c8b3700c40eb80f48b33253411b411183b204422cbc6ff017515ee20f84548aa700ac22b44a1891e15321d8c4a10e4108d613982a081f7107c7f1408181fa055a008c0fb03f21c2c3888011064a020411a83b107de0f8a278c8c700dd13a620f8458898701bc259c6ff21760f9a258d0db028d12b646a806e89570d6c1fa44a98b56097a253c42508461a92188c04f0622137405444a3868a0faa250d0bb028d127e36a86b8892b0d342ea447181e2140a234c2a108cb17f4016407180fe01c205ec05f01790186030912a80db0844036446389c643fa230c5b11ff5117635e8ffe829307ec0a443e783f61d0a1eec1fb21ad06be03f904280e70c9c4b9405b80b601ca037c05b00dd020604081ae812301fc04841b1810206c21edc06108c5023603f808c87b3018423043d380c211a20a3c05d028d051602e8144879f0214256408f80fe023a1e4c7e30ee90f163f18730802f1f8400b43c38fc21f1a1e0c7e10e490ece3f2894686b71e543c943578f2a1dfa1aac7950ecd0d4e3ca8732869b1f0c3e043478fba1f32196c7870fa90cae3c387c886531e1c3cd43258fa21d1a18ec7e70639005e3758016863b1b9c00b40f581b6016c07a430d8b624082174c6a920590b9e0298ff885cb03c47e342b780ce0ada171c6bd07850b8635d859885971aec2cd42af8d761672156c6bb0b2d055e032815680fb018c03e42ab8d7a0f22154c6bd07890a9e35e83c085071aec2cf4013893a004a134c6a7204909960258fd2848b019c7cc423b80022e8a11cc001173908be0008b9a845700045cc422580022e5a110c001171d082e0008b8c83ef00045c441b580022e1a0d6c001170506ae0008b80834f00045bf41a580022e120ccc0011725063e0008ba0829b0d1406841418c8e1b2a07ad19100dd030e107806502e2421a05fc7dd0ec902ee06e887881731b7c7d140b58c960c5204ac5691fc101d636b85631fc1010e2fa86ca8077084c2f1825a806b173c289859c805f1b1c2074013800e46a400383370d7a0f9435d86990d22004c01a8b3106ee19cc596862b005e0b8201ac013006a010a009c007213a304c00383370d7a0f9435d86990d2200d41bb8673002500d600383370d7a0fb410f909d006900be32c8b26802718ac1708a710ca60692008c7e50e69001e01d8c9f000e00ec64d4007800e1a4483480110026069c35d86bd041a074400d869b0299004e01d8c9b000e004401d80c1010a068402186bf081e12c4254801323020af4105802f04163224617820700ba037c1f890bf20a500be042906917da2fd40d583f10331004e00381a120d200ec02186bf0022103c25884a90182021435e8013016a411401780b900ea033c06381f7012a322405d8c2f21421af406f83f120a6030c4fc871905be1f845ec872b029102ee00386c30d761b0435e915701fe137c0e7814f0246050204ad06917da2fd406f90d280eb41a40d08043005e02ec36186bb0d3a1a6436086bd2112074401380ff03ea0e4405182a109aa182a01dc011000e41a40008075173232b46488bff05860b24822805d18d2314c1cb8267054e1d543dc8713012a083484190891786074c03f80d9060600ec0464095800e004403a800117320b0c63482c918a6099c656904520d22ffc02e8397054e1d343f287691922068402186bf0d7a104c61d80df07e2) (ReplayFast.packedGroup 6 0x258c2398a270196031403488531036121c2428a7b14fe3dbc76d85090a06201c0c28a8384c2134439e4a7f944e171406280691482063476a85830a12201c2928a6c94f7121423985c500d2019453d8a71948206345388e9294f7036c242848708e61714062806900ca3a6c7b781610a06130426a8dff006201bc3809127011e074c4098021003229dc09ec3a1027929de0958826903711cc2e280cb018a01a40108f890a12140c4038a770ab2120c43288131ee614842948125030a13142e7881b1dba195c11681c9109a29e636e894694ef01a440380c50a12019474f8a270b8a3e1c0c685830a4a29b476e8a7182c2204a429c47908fe214c6614a6d8e7a28d2429c47d0b8a11cc4b18631148211fc062850309a2201c28480671e2a289c43d861d14d63e4a318c4730b8a0314033863108f211fc71a8e5b1c9614242818807098a13442608e571466214c72e861d10f5214e5138a6a85b7016442981fb05b528ce20e84e1019618542e7858514660f4a318c96308e6289c06280691ca614242818807090e12142608e4f1c92131426a84d11c9a36cc01880d50c623954535c6850d9518c604280691ca6019470a80671c660164327832f0c321394316875f146a211c715822d03f644da316c6310d2618b251bc5af0ea128d606580c5146d258e03489631c8211fc722496392c629ac0c38a3494d701a4534ca6b090e11f47a54a3588e617140348a6892c711cc2e28065146a05642ac896308f229b42c1852714df3a0c0b08ec494db3a1c0b08ec8946b17140328063146a06744094a6b9e8e11fc7a94a3588e617140348a3514d3160c2938a6394c6299e24284791e95298e7a1847f1e8928d6239856114c611cc062850908fe11e40338063004a00647a2845914963bfc16a8689146a3d52531ca2700d23d2406585cf018a140c284806700c61694530c65b05a9296652c8eb103b2374252cc1db03aa372252ac0691ca5293e2e288128ec3142c2d7876094971aac3b94a43804a0064321864108ad29060c685270b0528de0c98260946b18744314a33a1560f3a049c025012528c606580211f4e072a513c0cb00c61aec2e78238944328746858cef03ae342250eca1d19ea076469c4a1d83b6075467940938c8612e2002c015000a024a50ac55f10112846320860a92fb0194031897c941b19243654a098d5224a2500c6a913f91f9603480631b5218746cc45c58fca1aa42e289f9819601a403289f90b9d27f603480650a1615423f2c0650b8a1f924fcc5130aa11fd66bd81631a5117162b487f50b8925f64bc897d1a220194031898d82b634a24bec06512f2018c6a2497992f205840b38e1092f338940ae8e628feb032c2e785370fea1abc35d80c50a06201c80a45c58abe1712403c0c50a12200e32185028b8b15a435485c50feb031435986d50a1117162b487f502b2018c11c80c5004200643578979100e200c28485030b8a04da403c3a902b2008400c8807100225f2403c06900ca3a9c74e8e6908fe201a4bec15d02c238ba401c06500c634cc4018d4e92f3056406580c507520982401c15b1a3920061d1813a8feb15b440088eb1006203440a8557100a0f5424ac6d3092a1fd24bac3d50da625ce1f9896f86b61fda400c3a3100125a62d381c103dd214e034806700ca05840b38e0d1c2a186c70c480790a6201c119884492cb1344365496380d201940318e851aee0584763495b8c920a6c3b5c76b071d1dce0348067034717ec31740bd864202f2030c0610345080e10082030ee5255e34f86a304fd25562d381f484cf099c19781a2929f04ec09a894d8b6214aa4a5c04501c201f23abc4cd0ccb108425b45918b2207421a8c515085e1a92196c0c5084201540164073810a18ec13580bd034601cc3ab8351065a19924a4c42f0971251e35e86ca92831b7c365493f8aea40c249ec2110fa51ebe3d7858892530ea446c49258d92248e0f881ef009a02a248cc5fb0c151dc6306860b00ae1dc248bc381023e0e4a2c4c5bb0b11245632580a3062d241e21c84490059240e1ea83f49203014405648fb851e0c4a47cc28f072923de236862e91e701ec16b48ed86063772475c6d911d31aa4359459b83f2166a472c6a70d65236636c86b291af159435c48d584aa1052469cfa10da1234632086ca918f389470d81d71b5d22de2b7852a91531b2418b41798d5605e2451c5a90ab61d42450c30105fa3792440cdd305fe3bb243fc50d055d21f636481f08efb0d1c3be486b8bf61a92425c86b1096389c0ec8dcc90d721ac75648798a260aba436c6a90ada1b6435a486b9c3a076c6e2484b83aa075c6d8427b84f609f435248498d4a09f41e3484381e6141a420c4e5083a18741e9483f810a138c1d9483d81b2037c67a483b873e20e60938394860f0134072830901510bc6199830704de0bc240bc04900f91f9e3f3821104c2205c12c48378cb22be240bc3af1052205c10883e507d60cf41e381df072620ce14b8b14905701943f248298b5a156c40fc50b203d207634f862e902f0df41f247e7842209843e6c6a90f991f96034854c8fc7014c09d47e18c4a0ada3efc0c904c11f362b287cc8fbb4624046465d81aa00c41ed85e70a06074c32e47d58082044a3e9c33d01a11f4608481d08f9f0844068405d80ba424a3e6c6d70d610646074819100f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a942398a99079e11fc04241af880e1b2a042c3cf00c606ac26084e7018a019c0328e351c32290c26884c509aa14241048e571b6a021420e803101aa06bc1e988411cba1a2471e832105b629b471841af81aa02140338e35019a0164011879f223e449c89181af064e0bec1798e38879f018c0d584c109ce032c062806700b200846868a4309a2131426a85091a32107468f861b08c61e7c83783cf0b0a161c68481cb14da07d255dc60d157301a4032869f0d261552554c65914ef0f54368480b953211cc40585eb00d2018c112881594861bb2405c473148601a40318225154a2a6409e85b7018a0194284850309a2131453b8e151c9a08242718aa90a3a0ab42b0806900ca38540318d17044a29b47158161101620342dd88149553018c0348225018a140c53b84d51b6601fc2688a430d9601a40328e1500ce38cc0318d17018a142402c86af0d1a160c71d8159000529de0c68a410d5e29da552c47315320314033806301822a945218aa914c329842844aa980c603043764aa588e62a6401280190a46134422a4aa18d462a6e34b855483d3032c06281e9030a096a54cc13d152716dc415400381ba0c841d9805d0dfe000c0374773819a00942e38631a132001a2edd109044111d623a8f6f090e3dca23ac4830ee504f623985db0c6204f423a8a9b08f211f454c8a930bbe3dda54cc475153618c409e8a9908fa11fc23c800108e61b2c5218f78953718c409e847515362a64000847300d2177c5528f87090a2a847b7496d864e25b2552c475090e120c318813d1536177c54c800108e601a47b98aa18d96290e06284d31486141254dc06915352a660348a990bca2a6e7c284871f112a6623f847d0bca3e42103c20720992a4e01280190a5228ce2d584548903187440844758c6204f4415823908e60314034806314661414549847508f6120454c8d8c88eb2a4c23a823908e603142828a9994863efa23ac06900c6367423a8d929527031423985050472177c2f2806300d2366423986cb1b4e290c23b8d8e951700643ba8a898c8a1b2a519c13d00d2018c5198a8910e23662544ca3300d2018c53f8d8d0902367253fc06308ea11ec6c94a338c6204f4415823909a63efa11cc06900ca40d209ec6310bb611cc0348063004a006409e85e10be208e46be8d9b031a36ac23b8a331b2129de2938a6b10a523d647a820a94d7149c4a94187802608aa09ec631027a11e424280690bc23e2209ec6310bb604f42f0818692a7009400c84590c8e11520c3c00108e6009400c89530be229ac0c38a338a4e11645198454830f06340c38eca94d717cc76b4a338c8e214a4a9ca3300d20194010801901b629ac7b88f491d3a149c0c681fb027604dc1c681d312a63bda535c47308fe17ac2f8855b1ef60004012801908b2050422a49538b32254a519c00108e60094010801902b228cc293845908aa04dc32385f11f4d28ce03285e10be63a540b08ed68c6304f43184a279afe11dc6ba48719b1e11dc6d34773890a3e1a2edc5db027a1dca3dfc5af0a1614c23b9c06300d2345c7288e53090e393c2f086318b8a21c22edc063035604f423980c500ce176c23c847f08fa39647258e351cb617842848503100e130426284d11cae28cc437861d14d639722edc5db0f9a17122edc0631a3a04f42ed887100ca018c2f38567032d176e03185db08f6347a2edc0631a36178403187bf1a3504f603185d10c6217142ed813d1a3a346c3df80631a36019c6868d1d00d2345c2e885c508e6009400c85610a6e347c23b861b1a2a11643b9887a8f7f11cc06285030982018c2c185af0a1614c42628d1900c6019c68680691a2e347c51983c58c3621ea09ec5db0ba2289c2e2863108e60314034806700c604f41e28d771b321424403818d0b06149439e87bf14d618b440888478466211a3dfc06300d2174406284730a12201c6cc818d0b061494033806900c635846ce8a6b0c32367a2edc5d10b8a032c03480650aae21942a685cf14ee1da209ec5c514ee04f431884730b8a03141e287bf0bb62a2c2848807151e29fc5444a8f8c9e01a403386170c5a2044119875f108d29fe30e8a7e951711cc062850908e6289c2e28063151629042c18525151a289c4038a6a951b36b423b8d94951711cc06280630042356c6d48503100e0e343f186850ca92a2603380631ac929fe32785c500d2019c316887a8bb718c403185da8f7f18c403187bf0bb7176c6bf47bf8c6211cc2e280c500ce018c0c68da51ac61efc28184770c3613046c784c51b4228cc43d47bf8c62018c6d345db88e6018c3188d7b00ce35742e28025003211dc30d8d750a4e1164525887a878b018c2ed87bf078a05bc53f881294ef15644098a7710c929fe53f8d7b030e351253fc18d030a35324b1c5fb0c1904f62398807018a140c284828100ce018c4b1868d05a6289c09e4a7b8a4a1b2a09ec6cb004200642d785b3027a214a538c69f0d2615424b1c0670502018c1684853804200647d3813690371c5c37f46318c62258c2e2881b10a621944fec6ab13f9259623980c508f211f47bc8f910a0613042628a331f19214e42984730b8a29044b28479198525960348cce90a7019c034862d08e617140328487090a11fc4298a7100d23e1435589f890a7289c062806914fe3dbc2848503100e1a144b2481b8c62) (q (ReplayFast.packedGroup 6 0x290c6fc84851c0101060348063044a3efc36585f1105500fe0ea81d3019603140108019014e16ac26a84cb007e1bc40e5403f80d2018c11284731d6e01c42418eba802b01a40318225000611cc0328d771a5e03dc00a8d99007e352c0ad81fb028e436c3a280410bd6024c06b808c812717ac2e8806300d2019469781fb02b6089411b81db011b01c467f404180c601a40328d2f000635dc01f8d4b03f603dc0ad81470e5e433c394847300c601a46a580c50a06142433c808d012600e40208cff09aa3632049c4c1224e018c03480651a5e03dc0338d6100b2021467f84d51b1a132c0498d971ad6106c0414093818a006405282fb00ce01a40318d61061235bc19080df06b102160ed8084811b1304391912700c601a40328d2f1a96056c07b81d3011a33fc26a87d51b19020e041826b0639023601c808581ae023a01fc06900c600546cc822508e6031401f8085146a102428188071f4d02160348063002a17cc6cc403f8326032c06285f304b50056031806900ca34bc0af8557021e032c0108085002a33fc01f8d3d039607940f081970ea2202201fc06300d20194697815f021e021400a8cff0aae08940628019007e029c052808d09ae192c03480650a9a1b2c20485e904c50236031806900ca34bc0af8557021e352c0cb81d50ffd00fe031806900ca34bc0af80f70402051c39487232152005467f8557021e074c08981b1008200fc6c68d590eae365c2c38d9b011a065c40485b10ea10236062831100c601a411280cb03d61b2c2f485ce802b018c03480651a5e03dc0468d3d04020ec400a408d8072018c03480651a5e03dc0338d61019600840e581d103a6044c39083c121761c3c37981471b0602cc1de808d0e0a35aa042c55700d201943b4854d0b6e172401ec5c510c9005601c8110801f009400c85a91465003634f8530800711cc062806900c604f454c8085000600f42818509100e024c0068d1700c601a411281e91a9636740c680671ac2003c05e86851b3e186400a40bd80c601a4112818d08c5005603480670c5a1a3c43788110dba211a007c06900c60634112868d08c500362398807018a1424034806700ca018c27387e7046234546af8d2d1b2606340f482090c3635240068d6d0d1218b45468a8f10dd003630d832101be00341e9800f002a02f2118c4730fce139c0628503100e1424033806500c6106423b8d1f1a6a06340f482091aa23594118868508c508c6034806700c618b45468059065e187443788110ff60f4c88f8231224506063df85828127000c042807380d2018c039403d8006021454c806900c600f404985f31a95024e03180930be63522049c06308ee17cc6a8403d800602140348063007a01ce5138d76807b0c940018085153204f403480630bd606046c6803d1b3901c62f88070807b01a4031822508e617c401e8cff00e31bb4365403d80c601a42f8822503fe11cc06b803d0d9603340348063004601c434586450d06024c6b782f31b3e365c1908d6b09d618640394071819a0314034806300b2008c28284c10c9613241798d971ad6138c19380710e0b0bfc1808d6f058a35620c0ca990ab60602376c6c5018a136454585048303021400180630302345423b870483030c9454c813d0b6e008400c818d0276060430d83a3157221ec240c06900ce1aac3174181810a000c0318d9315320634001813d064a1594010801902760e2409b82230bd61bb427381ff019a032c062802308322004279864b09b213243fe82f303e21bc40e882a70f4e06041fd837a8303088c03180590902060441e80d719f5120619084808f4f139c06680630f4e0f4c30a861d0cea36b2400c473018a141432088608ddb04f454c86ed0fcf16dc0348065209d1c160018063173d12061938d66880f019403183cf9a5a11dc69a432580060214034806700c635846af84771ac9000e54c8325000617c42f580010d95000e1928407090a000c0008a9908e60314034850909020f3c72981e91db912062398325080e12140018085153201a453180691ca603142848503000201a4032818d1d3e0584240818d101a1c142c1873d100a08b43ff8131075d0f761cb83dc8b33166403747058042006429281370b5a160a192c407090a000c1e7832514a90f3e04283ce864b101c01b848500062a6409e847300d201940108019031a3a7c10488070f8e174476e80db02c201bc3828325046e074c2ad81368f8f17cc403479f87fa1f9a203c069010a000c7a18a991c920194749800108e6031420385030a12201c3cf816103d23b523cfc18d10261206357846394f6214a203c069010a000c7a18a991c9206340328e93004200642f98ed502c2204c2b888008357190448c400388fe11e404281ab153211e4042847f080e17cc00181611db1101e001847f08f200040428a9908e601941e78e4b080e058474b4407818a14244038ed903d307a453643cf80d2298a001c08500d2298c54c808508f211fc001818d1c95000e09e808508f211fc0d5820909ce0f3c3fc806900ce016478580031e5a1a2431684811ef90f3e06284731532142416dc565102506ae0328e96810b2a640428473004a006406287c70a0502162398aa5153202140c685270042006409d838d004a1164535813d0b6e2aea042c4731532018c0d580850b562052042c13d1016) (ReplayFast.packedGroup 6 0x37ea038c0db0002003c256805980e23dea01ec00301ee023200bc03d0006005c0ae810f00ca018c02c81971146202202cc18d007b2a4c00880170006057400a810f00ca018c2e28813032e1714239847d08f211fc00080c500ce140c4038509007a1b2c78a89650d0a21ec30e8f92807b019c05984d107fa3c247ac83971069005e00180170022043c02c818d08e60314281806900ca153451b85b7007901660af810f08e601a40328063032e15342db8239149e179445185c914fe009400c800f1486010c51884548087043c0318a1d03da1ffa01cc81d0aa1005e0018011021e019403180430072065c00b845f102227f440440178086018c001810f00ca00e40cb8d4d00ce358c117801108e6031402c8da708ee363c118800f1b42340c20e801703b613043ff87110a0500e603180671ac608bc00a8473018a063428188070a1200e436e83fd1b0a1b2c1cb85af105d00e623980c500060044021818d0a061304284806700c6358c07b80150196097c0e980731a0600e404287290e5e449c83d808f01b235c43448da90fca0b141338d5a810b018c0338d63019a032c37983eb1b09020e1a6879080e7018c1178473001e21c2021c063045e00540018473019603140ac815b1a9a010c039818d04c101ce087840900e617bc299813c80e7032c0628503100e3e9c12d404380c6000c0ad8d4d02b211cc031822f031a290c06580c5008500560018063002a01cc041815d02be35ea041c073002201940318d2908fa3a1a039c003021e00544be815900c60304008847300ca01cc694847901063a0a039c003002a05740398063002a000c23980c102b2043c4be8083819603143e385f30087140c5418508802b018c00a8011144e018c03380c108e6031402184d10106298200bc03900fe03dc0fd808501ae1c3c38590db002e0ecc15281448107010c260800300c6005423980c1001e33f401c80651a5203dc0418d4503f60214258870e810717cc0c640438006043c23980c5004a006428188a308a9003e52180c509aa140c28286db001e1b2a00ac01108e60314034847f002a035406d8a6314d237d476684d50be6140a01fc0250032136c01f4015800600cc037801108fe000c0198473019a0314034806700ca01640118701224e298c5348eff1d1200542f980f70a06130426284d51ea237d420e809101060bec1798f20802b1bfc85d8701000600cc008847d021e11cc033806500c601640ca87f900863b247438efd046205240fd80f71e9e138420e80150639010e0318003021e01940ca84730e02449c01980c5148602ec28184c109aa02f402185b7149d02f673180851b7902ee03180c1012717c42f586ca8087000c37f90bb01ee010c76580718412051a021c0710005005615283b2802301a400a804314c6024c00a800300ca01a40218e8502ba00440198473019603140108a430be6140c28484c109a213546f780d500de1c04893808f03a607641318eb50dba251c0e44093802a01a45348043802200540018069008607a40498f2f090e3cc2049c1e903ca00440018015017601a4031822508e6031404980bd1f82140a05dc1eb01ee057406e810f08e6032c062806900ce016410382310222121c7888f81064202ec37f87012176449c3798f5f07fa19741008f888223057406e80cb018a01a403380591e1e04447bf832101760ff437f8701224e19741008f848463009400c84c51f5a1da422a42079c02121c6ff4201841220fa0f5c06900ca3a6c2438e9e83d311cc008806900c6089408941e5802200540348063044a11cc089847483270d3c1fc418d8bce20aa09ec39d1045044e06580c503261f1c2f9825b0a0614242d98a6c82230374034806700ca3a6c7878f5d0642081a021c04308e61f1c05ec47300d2290c23a404380d2043c23980c5004a006405e804308ea140c22a84570bde14b434f80df858a1832021c405146a17b402140bd880a02cc0348063044a11cc0628fc10cb61422021c40500d2018c1128043146902ce06580c50b6612a2049c4d508e900460088069186d010607b8040811b036c01984c280e303dc2594041896602ea01fc52308a9004600881fb00ca01a40ff8e9d002a000c0b38063044a043c23980411f7e17842ef803f032e1bb40fa87fe80830194034816701b600cc23980c50a06130474f84851d2601bc26a87011b7e449c0424011802a000c0b380db006611cc06580c500d200840208503100e1424260808d00e2024c2d985a509a2072c52c8011090a02cc38780851c0102ce0b380db006613c2008c0cd019601a40328df91d263adc04280f700221c3c7ab90db0de5024e260816701b600cc0348063044a0164365865b0d0a024c242806f0dfe1c0489380851bce380c6fc8321098a1c5c6fe409382ce00cc7008f31010a462405d4071818a11cc28488070a06135426584d702ce036c019806900c6089402c86cb0cb61a14038832f012612147b6881b00dd024e197816701b601a402c8f811e621c5c2cb408d818a11cc281801500d2000c033808d1bb6135478384851e210236032806900ce39dc07b80c50a06130401980850e1e436c1f340719eea12147c54041802a000c0b380db0066010427887448083174400a800302ce036c11b803f8196074c01080690006005401f8a59039616840ed84730082))) (q (ReplayFast.packedGroup 6 0x1f761b884cb062d1f562d784c50a56143c28684be8f8f030c2a647a7845a089c45c47919f3a14ac29684210eef04740164773837a07ca11bc02d026a08da23ac47512091cde2d7844d0e6d1d5e07f81348eab1b544f1474580062172399c00310891cbe06790cc87f3020c1fc45d58eb21752394c029003e04ea391c025097d1c8636b86ca8e2f1454016470d86da0c6a31dc9f30c762762124c24902751c2e355854a8e0f1aa42a5430b86161c164df86ff897e1976217865c88bf0ccc22f427d84fa09bc30646f78ace152a379c69f0d26152a377c347079612c2376c215020a072a357c3d513111a2e07885088cbb1084305463b939a1ebc4fb45f1938617c44e445f588860fc2254c369095117c64dd89c50f5e26f22f6c245059d17ae35386288bcb26441ea89808ba3194c32f8aec8b33055c2aa4597805a0e142c8c5170d4913ae59b85bb165d0c2e18584b50b4a028c1ac859103e607c4170851b0b2e0c6c137805309d5165e2cb833301de0be465f801d047a04ea2c8c359096a06fc0dd80a30b220c6c2cb836b197d165e01180cd05f11646137859086df0dbc18d4591852213aa2b2c0cf04c10c2e2d2830b0e6113c61b4831a8223044457944eb85f2135e066802c89870d1c258c7f30da1106e14e861086170c2c20286d7138d101e32c86d087b7015c18d430b8616165420284c507b61c1c20389bf0962142420d86930c1512ce3bc8f9a89631a3425444ad800620821f8c2930c250f6e17681c7096a208c1ed83f1005912a6149831a88eb08a4455446988da18b2231c00310a1077611681dc88bf0cfc347441b90ce1552203c0c9018e0be401381c8880b16943bb43f181e60a4418d43e786d60c6a185c4cd06150f6e17581c501a10c2e1858613137d0f4e3f486d0879f087437743c5914222020c6c0ef031901b6078806c878316a445b422f8b4e08ba100c5a3040100fe10c803e812317d404843b38436417a1d8c3430fc10eae1ea86d286b3169c399434d820a11a2197c21307b50c961ce8754863b1b5c7e543118d761af40e78029039a12fc10b800686131af406680cb004a1aec25f83ed000d0b6e1be82a68217086408542a58abe2802135c6d711ad099e1d5886c84c7086437b4231840e08c40544239897612e42868237884214c2118c01f097108be0e082ca844b0704111c2e10d460f1a104c55d0d99081e06482f3005612e2100c1c1017507fe2fc80c31f6d07ae353892883d315ac2a641e581fa006c0148459035b28dc22b418d880a097a0a4c6a10c5d03d60b3803301e901861be82e2800b001403041479ea23d5431d8f20828b16a4296413d8c6a2cfa089c11115e2194457b41118cb2194c57540438062010a085c10b0b2103de070870c81b3011c07e8173026d02ee28682e08167086409f40858d4a129c038c6030059017613a900a808703543ee806e807f164c2e7403d8b5a1b6c544401781fa0fc200ac6ab0c51004610d83ea801f09b415b400380ca004400b8003001e11f423f8ea2801f01940318d3108f634d2001c06500c6005c0d68015002211cc001800f02263482007c47308fe019403181ad022639aa001c03d002e0044001810f08e6088c01f847908fe010c007804100ba019403181ad018a01a403388070a121b2c3428dc11cf23aa431681db0c3a206202ec06509a23a5a007c47308f211fc0328063035a003c74b404388e60314281403f807a11cc06285030006005c0328063007e33c40ed8223007a00440878473018a01044038509008613441e7404380c601940338d25035a01a436586851a6a18b430d8818808316cc0fa403f802e00440318065035a11cc00783ce807b005c0088003007a11fc2f085f300ca00fc02081ff1d4d01060328e6a807f11fc2f980651cd611fc23c847300ca00fc74b806500c606b40078dc0807f059c06d80330ba2076c2cc403d80ca018c00b81ad0022024c2398a43080d005e01f8001002e00542398113010a000c01f815d0ff2004423f8479007a005c07b810f08e6031403380430a12140c3df85830b8a3b64785820909ce036c020805d1e5a0cbc3448f7c80b316bc2984043800600fc0ae801108fe11e4019803d002e03dc23985d10bc23b6406d807100b100fe01e8085002e000c00a801108e6018c01f815b017602cc2f98042817b07840534043808611dc6a440b3821e11cc06280b30b06142c29885af0a0502ce05d84730abe17142db8ab9090202ca01fc03d010a005c0018473007e02f450a8582817b043c06580c500c6008400c850b0a6216c42d785a304b61ffc0e580a7143900fe04282db002d00f62398017002a0044001806700c600f401f815d0176010c05e855f01b204441e28d40822311cc08940d988e601a4033862d0222290c06c4111818a17c4342850881b3057423980bd0a4602ec36540bd8176009400c8459149602ca05dc0630ee606d2059c06700c6010c431861b02263502021c0630226354201fc0170166157c0428808807b0214001815b102602ec2e8800302b6088c2398085002e00540348065004a006435686af0b8a16dc3f3855f0aaa11544a9851314621b2c01f803d008502ee001815b010a005c40685650006056c059c085102502462048a34811b043c4514085802a01ce1d683a1104d01660fd80f700b2436c3a2823703b6) (q (ReplayFast.packedGroup 6 0x17c44e4427d8402024413e8a991602219425287af08c62c7a13ec201012217c413e863b8daa02522f8c37d0be1118e1be87dd144e19045498a1108c618322f8c3a30e49118e0de919685b70a5c307420184022a6404882db08c617561be864714c206f43ee8a270c16183421e8fa885b708040488b0f0122080454c837d0fba29fc0de8b2116162c741be86bd160216ec25286cf163617ec35584810d4a1454564427d936a26ec4e184a50be1080604886bd141217542d98a1d1142080421e827d137a28242ea8a1d0b661af44508201087a09f40488933138627144e489bb1326194c1a785bb0f6e1a0213ec64704fa0df416d83c7042e06f431d8acb0e8518ee146863a8bab02442ea8a09105e26d22eaca09012213042ea882f86fa1f740488a7f037206f449f882f15922b2e011863a959311547d4860e905f1454417463b805a18ec06683eb05b520be35e86a9127e1a923eec12d053e0e4a2eac9bd1376270c4e484a50be220bc3ee85d4957b12e400f813b14f52aee02881f29573194c53b4201943a191c1004785878e1e141714811869e19fa3a5c4490c1d026604c85b70b8a191c408844f0e951ede3db87d6954b1b1420a4a9b85b218fa54cc091138d00562fd801495271904530881107060e144834a8f856618ba546c6c50c2500562368014951719044b14a898c82184a47bc5fb11ed2a0e1d3819e8bab16ec2ea858894ff22ac22e8851003a00ac22a860e94f707bc0f980e30151298e00e802b08a92986455845d0c19295614c86129497292c3054a278bfe17f45134a4b927e22aa3a5c8ab0c8e182c306843d2002289a100c2010dfe1d2c5134a1d8b66191c00f809f089e27f249fc1b9038217fc2fe8a61144d22ae35085ff10a102663238099045d09f613e863a91032854153463b94aa289a100c0c50a1102461008091087e114428582a50d5224f451340918402114421f844b0b621af431d837d02620e441c98609051a1b2c50e8a2701221d4231dc2010c7616c428681c1127e0aba31dc201089618ec1008451087e112c28588ab11022762455c6410d7a258c52586ab04e6289a440c9b913de27dc4e689e90b7622aa29bc6510c7d08062d888810a1a08040e0852b0a6216dc09887230a6a14dc2ae893d10a21a845088a6313e629ac4d88a6d8c6a27a2535c62f0c5229a615a867294c727cc4f789f70fd7194c3f5488190de16c428585310262298c31d86471102182a531ca11110316c42858531025e22040658a618b9e2ae252ac0cd05e5293e20882c5082528d650082e3146708440f7463b93de27344dc84a50c7528c650a82e2944f285401681bd10a128760fa81ef226606f4062802c942b0e0c1c2802c940307bc0f980e304c127f625f84de92cb0d3c1f9495386660bca49fc44b0ff524f635e83830bfe1a9246bc4a50f5d22e615d86b29157129436748a18c82116a440c5b10d3e17fc3bbc5fd0eee14c2438c5fb1fc5204630588110c2521be2d887238a161c8a436c0cf043e404205fcf97017e1e3c1f9486b8ada3f52433c2e3078e0cf400848638bf6183a430c6bd005a0e0c04247238abe14aa11bc44b03bb191c305402583ba1c8c01284bd0e0a277a012c72303ba009411b89ee8e471c8c0ee845f13bd1c8e39180250b461af442ec64308b51c8e0ee89ee8e0f19144a346ff8bfe182a0eec707004a077411b84bd085a3fdc37f42378e461b5432185af104212fc0158029003e10b421082370af214aa383c0250a1a077438387e10dfd1c1e01281dd0e0e214e2af82688e0f00940ee850d127e1dfc37fc55f0e0d07760ee86ff13c521461e38ffd05c5077601285a303ba29e432089e2908f168c286852b0ed21cfe210849d80aa115a0eec9e303ba117e32087e683bb278c012850d0b460b840d08201093a112c29881ab021e268447189e909e627640ee873f068e117c4fb48458bfe0a2430648418bfe0a2c306483f8d561a9241ec5a30a1a20d602b80530a611c16320865c804b009441a86430e09130e32f84c308bd20d601284ba905f26ec4e489bd138216ec367c45f20e21b3a37fc6410dfd208635e8fa68d9f197c367481d87d6404240dc4f30975206634b86a10c5120262dd8ee2804b009432089be804b20242d289bf004a1fe427786bd096a118c3a184c50c161a7c3508693053207f23a1c6130c1a113c3a1481586ee103a112c97314ed02662d287f903820894170869f0d4611741718611067a133422782f303e20264011893c90231a8422e480d8ada3f82124c6a92049026604c81f1049207ca405c33f054d0cc61bc8330901326fc3f3c65d09711f762ab8268844b169c11247718d5621aa22fc65f0c790d8e22f82f28447013c053402584461f743b883630fce12e4012837301a2039c18b47e7818e12e400f80a70fcd201e1a4831486c703241b184b9062e007c053480586da1652400c0e7014d1dc611189bf05da12e40128029085e1dc4483860b0c2610bc14e802c8fff0b5c3fec0f706351fee21084b88ff3146c0e382e08d5f1abc4f847e1884e12e23eec5a703820b8421684b8895712ac3fb459585260c52185c2a7042e072a111c30b0b4a088c0e287dd0fc203342ca87e987d60a9a3f3c36d062d16562d2822300d201942ca8a9a8fc30c2c2d28223038a071c25a8373062a0c5c05082850059) (ReplayFast.packedGroup 6 0x10fc5c48677019a2b8a5c4c1fd0ab6271a5c3c16702b6349a0fec641108a19044e385b1064e209c5a786bf0d0e3e745c386130c1614c43508693023a07f25c3c9c7104e1a1c21f8ae3170b271c2d886870a4e1dd45bfc47103e91a1e320845114a90c9e320832712c60b1c16280c10572271c2fd85b10d961a1c5254777a13e001a193cb8505120a644e385b10c8212b4193860b0d3e1dda193cb85095a0b1415c82c705120a645be833306ce0de44e3843f064e155c5714327895a02a42d88b7f023a149c7f18b2d064d2dfe25680a916fd2e161b3837906ee271c32086130c1a11442ff82b7170a0ebc03e82d2970b40644e34701a1521c025c1c6230d492e061288710912f0f4444b43e9843e0fa2193cf531e8e3c7c6f98d7b1e9e3bf4270847f0c360354193800496ff03448c281f296fb19045b3cb67006905f650a817c95d71144575417d8b623e740be802c8acb03242b24b7b841a07423f1c1f503e203fc3f14b7980aa04ea586cb0d15b52dde10881ec96eb12ec0034b73805a06f45184b718a2a10c25b7c1510219010e0218d7296db049412585730bf207b4085852c860b0b7c1824b698b921cc24c6cef31bea0c04790497992f235144c68d108417088410581a696cf1af43a94b65887e143c29845918d5616425b1c6410c1923b678c88ed1dcd2d8610f82e2927324e478d8de906023bba49cc93905fa0c0c6f049399baa0bfc77448f587aa0f4449c41f78442001c47a81f696af048c1304a93837e2a4a199c33305e92d4e0638502969f140c59bcaf30d1d0d7e57985028417419c1af82ff04152cce1be8390966308540828156965f085c0e84b23861207c40fa8b2301fe411c02a8007165b10840164b2b897a17f4210861096532ca47168d1b02c2385a594cb271a62059c7334b2782b605746a648f5a0ca23d2591c02b004e422c58cc5c7000d2c5e1ea8a2c962708740cb4b0f89e61dd20dbc1b703de083c0864b09961225fa586caab079a294256cc3d107e928d625c82ae837706ec170417d95c604740de810d03de05f451a4a5794ae391a45acad9116927ee1e889fa9617107c57c4b0996ba0b7c5554b058c1a1a841c74b018c1a1a842fe85ff07262bfe08d802c95f30dfc1c0802c95d710fc5754af3819219da578c6db0ea61a3c576d033000d2bae0988aa295932b2450048b594ca0f5c50f45f1916a17c45874aa3922e0e4c1bf802c953b2a8c32f8a9c95cf04c41ca4ae38b623e74016811d0a591d4e2d6875295c3048c1ca4ad594ee2b543684a5794ae3a3a453c3cd114d295e0ae8d849427295c1eb8a1295b30f5456ac3d114151fc61e487f08e4316b43904ad18202040c3524acb8d4e18ba564c21303dd2af62d9870295671b1c0f74a99812e07c2549c51b05c12a3e10f83ea8c670f7c3194a7f8b5a2502530c3a904d5292e355862a9453107c513c5510cc2152a50ec24103be1e124f2c0c30aa1278606480c707d5277616a8817059d26de1ce8740936b0cdc1f549758fbe0e3a49fc51506a210c2436c1b910d9234e4b786d091670f542558a768f5313d4068409f8b6214b201ac0350f52027c59a48ab8aaa11b42c147a9806a027c4f1809f006a0df43d48131072611740e08b2503420e445a688ab073a2b12455ca3d0eb316ec1d5858b8fde1d642c547c98f920fca450c46f0c5121fe35586a500e3180403848498c062a3a417c43b0a61205636e8814903b15743a847df850e0a5401647d7868a0d0431647b7874e1d023dac5150c0220fa3d4c09f006a2c52117c07b0935027e04f8035161a08bc4e846cf91a61f5a112c3d50ca608922ecc34f12e5027e504809e8bab157c3a845898f6a1b4a152c5b310b9027e01a809f054a1ea42c489e5136e277c2dd84a511ae1b3c4ee89bf10a627822c4c5d50f52406c1868aff162e2c4445984a5046616243ac87bd0bb11ea64e5830d161117564cc830d15651716354855f0d610ffe0988390854b00d435e85b310ba0a944f0830d16250a9601a83ff054a40644df42a5813e0ffc01a85b30d5226fc285855f0ea2047415281b902ae02621ffc035013e0c345598b0912be2c5c1a785bb12ea28a21acc5690d6d0d4e2b686a902e10a9635485b30a161c8c152812f06a60ff20b8c3ad0d6d04861a78974813f07042d3809f0d520d6428985cd055e0ff43f084b906fa0e1400f8421103a29ec39180c9027602a42b681f102e2154204fc5a703821aa41ac85130b9a16dc32b85c5096a0ff450a809f103a04843ef81f087fb1af442488508243048404f81f286a710ec50a426786a61f12117c37d02621ea2103c01d004e04ea100c5b1038221fa04cc5cf0a9d02460f781f1009a04ea01ac2010382024401a8a99013200d41008a990382169c048835910da081c3c286a30d2e0e1415787e10972007c53d813b0ada15440ba86b6840f024454c81c11156169c35e86a904ce144c35282af070a2af201ac20704020df40e0845d00c20f1c19e8fe7006a0d6443683ea840f08040e0837d10a2008c2ea40358b4e070435e83e107fe0ff44a38925040e00d411745f18ab22b82231c6f90f1d09f61d087a28403080413e8091163909f62f88091138508061008091161602442f889ba8403080413e8091161d09f604885f113790806100827d088628743238a4a84fb024413e8b210122)))) (q (q (ReplayFast.packedGroup 6 0x2c3261fc50b17f130f62b087508ecb0e0408d8764982b194431a867c888311045f34b838c9218425bbc6930d2a1d1a563c2df17b52a7e0168f9d08762b3a54bc6c70d8a29f426f48a78d7a1ba23e7c3450f9d227e031849715c5225e44b88a707aa0f5c44f4491808e1242180ca971e3a0c047784a9786060bfc7754a5f8d8e07d252ec21716ed1a2619c868906f513362669132948f0df41c9448194e212022d5c5050b5614243258940947f131428245ab8a0a16ac2844335866a0ada50cc2e305f1281e30f8b82940b09ec17c47fb898a1fea3a4c7490aa925465b18b14928b19141b68c14918f297c46344b189622a7c1e68a46927728fc56383cd152d23d647a8a1907ae297247ac3d507a22812457c4b107aa0f445034543927623d44a283cd12a115062a0854304f1229e44b88a7115d227600782d6912f225c44e4b0d9d9235140b28e6294b722d45864a17942e0f5c52d4c3b82ca05ac0b68e0a987330e418082fd1b7530e66db82ff1ce106ee2d381ba986f0f1c10b82a6913317bc238458f8432163c0e64897912e2262501c3d107aa280a55bc10903912a1e0768b8a93f70f544fd4a2f945e2a1c1e68ab6986b1b542e245d7844e22ca1fcc23307f2175a619c50b107d2c163208297160930be2d981f08dfb0d3c37e4c2b852e2a2a254c64909512f962b7814487572f941d54c29888a08222c0c58102e118e61b6868e8657192c7d340d58daa23a2018c0310c7203541958708984f3b0c0b08e8097bb057471f4a5994b22f72612cc25184e33dc17e8cfa984f0bfc1808d56917317ec353862f1172258a0a4c6970291309667c8d550606359a611c6a90d6d1d0e3238742984300ac0148386983f0a3c5704c1d8c8a116a60dc11902a215840cd400d8b5e112c006874e975f00a428c8657175e0ab21f3c09b0c960f9a60ccc1905da220260cc02d038e28c2381c43b096a1c0a20dc64908a2106a072c31901ca029a60bc5ff05161d3a60ac28f0629234e1e888d315b1304e0748816982309442fc4c0f89aa119a606ceff1d120e5c79f4c0b873a2052259c4b30f15201e1e68f9b07e60b644034c09812e0c6a603cad10059301605982ac98070bb41e34553803a154a600c04d01592ffe1498bfd8c9218325fdc0e904b52fe62d7844b0a552fde16782d100f60eba5b0c21916c107de360831503ed008e0158023003a22025dbc6bb0b461b2a26bc5b1176d011602284d697eb013c3ba4bf3963210840034bf18a161d4429580550cc52fbe45185a90ab62fb602a852a97b70f5c1da4bd98ca618fa5c6c6491719297e52f8bd917b52fae323861297d303fc08182e0959f16c4298433f867e1c4a52fc1db17b5286e79b861b1df518f63558849177a00b2258cacf14be0f5c50d40d581aa016a1a3c4b1068e18f237ecf9b079a1bf25f3c5af0a652f964b7890297c71b5c2b886b08c2f2f8c78686171e252f8e30d86191f052f865f081d903aa373a5f0cdc703b63aba5eecdb31c56075c7104bdb9b9607546e14bd983b23aaa5ebc38d08292f561a286728feb1fd40b681611d0d2f4e5e9816d02c239fa5e9cbd51a4d2eae5e9816d17552f560b18d7097a7356c0b18d2297a3009c09a4bcf843e0fb2330cad102690c460ba8660834b0c440d240058c360012331c0fd0cc52f3606385049227006c4894baf843207225c3cbaf170e343a489c02908ad129e0158029070e129a18fc31f06b9243e324860a921b244c48785bb1219087610e85ce923f280410781ee917b011c09d488991122b0c457822912152226444891f044e22f2444c233045a22225e4c6410ebd2f1e3628314978704ac1ca43598d520d625e0c3a3052e0e3c34b86a10d661b143064bbf95f200b408b8390977b1804237862e977704ac2bb852e8f671a8c34b854e8b87170c0d890a90f652ede7ce852a976b145c2a84bb383d60ea42f64bb18c8a29e2082c06514620414016461d8c3a18647a5441d9042192c80843d989c210741ec41f981f207e40d84baf82ce058470740bb8b4602ea5d5c1611ce52ea6354884c974f01a403380651d2239d430e8e8c974711145084ba1874e06725cfc6a9104d2e760ae815b1aa12e6e2d182ac97330f341cc4b978c8a1b741b8868e959717ec034806715952e563208b93888a246255ec0a315792e463208a5487e319241f8474f8c8e1d3a5b4c5a116d12a4e2d38a929083192442047838b461e0a101c1f904052e3e1b6828f05ad2e3614989629717011c03e4b898c1621144834b8580aa11525bec38107212db62b98144961f390c6bd815d1d0d1d4e2dd86d286df025c1b74687819219ca227c0cf0ce507f632081fd1f720a5c582860d07421a7c34c86a10d2617f43a983931482046c4388a2683fb07f422785b30c8221144e3844b08be182c34f8531023a12b401646318d2a1a5c086444f8c82113c52a41fd8c8207f4149836d0c1a0c6c34c80970ea6140a26bc0e10151117e2fe843f0c1506460c881f4864f184c30685fd08a907f63208b7d138e0c9c2d8868703fa06ac26b86db0d1e19ac27f8b0f08be2db403e8753164618c406044d78c8207f44e381ab087e1a1c42284d7095a2b8a26bc1fd170a06aa0fec9c70d0e16c41938641108a07f436d868f1712182c34f85fd0a6219dc08e84d6971307f419386410db61a3c4e38687108a) (q (ReplayFast.packedGroup 6 0x15840cb407380e6066a2bec649100d0fde0518c448107020c1fb419b90aa2b2c409857d17762aec06580c50ad62ea40cd825f0246208a5ddcabb0196031403280630aee066c0ce812504bd15f60318065157615f40ce824b00d2019419781e897530194031856b03392b2e5658855104d2b2e565885510c92b2e0ac8abb0196031403280631596098412c856f02622c3a565cabb00ca018c2ae87f4957721543a24a1b82622b3c42cc6a30721215e329885890ab0d6406680cb07d61ccc001806900ce20b442f885507aa2b2c55d8a1b10ad2aee0338065181927e63208fb8909b194433e47338e662aec4fc8569109927e64158ba913f12aee399807510992a661268a98951b015455d479d8ac21e72129c3a704a51ede4788f6a8f3b04ac1cf879d0337018c032819a8f3b04ac3ce86a30a5a16bc1cf8b6d151a2eec3db4c5d867a32423dbc50108e21eda5ddcc1f177e10dc5dd4a8d86fe1e723c3c4450aea1ac436286c70f0d28de54686b10d26183a3a3c6930d2a15d43a346278d7a24f42cb452195a214844ce462586760c4a22cc33b0629075676c8eb903aa392a005c41f1f62053c24582c100960af4031841f08aa189c312850b0ac2116408c8c5d00162fca22cc4550ea228dc364896308ad115622c8455198b191c4b143478ca60d1a661cf9d0a611ebe59a8b4d16922d143d78b249983313c2974bbb9f3a2eea380c51b0a3200b20fcc4db08cd00ce0fc8701006532fe0b28ee09917059475f4bdd97ba35ca603c1c70a36043247fcfd91495239e0638508882f105c47388fe96a3018c0238c06956f144c2a749ef87ca28543c2495592aa07b206dc1ed03ea169c597406f956e316406585a5175e2be2019c03301b6059c037495592aa27ba478cb511915163e32488f11082241a255c6a30a1e14443ef8726821712ac20340b3821602cc2c7852c997b028c32589fc82f705ec12e4cbb8abe30fa1dbc3cd0dc60eda53ac9fb14e932e613d8312996b0a4c1b68a8913ce0c6a659cd1302ca384a656c1631a0d23c6478860a92173f8c53848f188ca0a74309441791ce105a148c285052200b2473c8f112160f5c4734cab9f6632a23cac50b0f2932a62858fb70f29329e3508a4a876f0f341db48f187a20f344784ad9845a2b6264fce31173a39aa469c65f11a53276233831292770a4c54448f591ea24ea648c6970d3a1a8c5024c838d421a5c34e86a304f60cec004862a839307241574c598212073a627c119025200b2381c5a30e052ebe25a8bae83ef1af40fb4669842619a260fc577193d304636f8c108beb192c2fa4bb78dba2eda607c64b080921ae1d6886a91431aac450449183161242344c0f30d1120be2d7882e841742941054bef8742307a5dec6ab177907e60ea81f88ebb15743ae47358b461cd25cdc1e718b12c9e24c8c4e93e3142c5f749ef842a41524f6c6910d3219b431786bb1fee2f5400349e781ce303a3c8c5b10f21277e0af8b2690e317f443848058c9220124eac41f085214c244ec89d05a926b628590191736072a05ec0e301792676029902283130624543440388061b2a4c4c593097d1abe097811d00e111ce20f90b6862311cc4f742e98abe0c44174447393be320c36a89ed193a267423989ad0d5e0d62239cc8313e21b544f689d508e6279c33686591312338a239cc830d8a24644e18c830daa112c64884730a01328632286e89043208401a4c838d52262435849d58aae09244ea48218c9620824eac9ed0d52155c35b8c9d0d5e26724c4c55f1385224e6418b96892b16ec24a46af931227c464889d50d5e3284449823307ea1e343c489df07923e843688aa90c9e279c2fd90050546292a650c3ad13dd068e35389630576068a64fc129088e14ba64eca0913dd1ee636f87b90e99326621b852a992f17ec3a74c118b5a304264ac6a70d61324e0ff879499231f344f74c4d85123132647c34305a9323622581aa8b2b19241b4859496ab31cc12282a696a32d445aa865f16b52d46329865916a1322e5ac8b5f0ca22d72613cc271ae532262d28647096a10f426f4c878d5615420ddc5cd037532163228293151602c44024c83902a1d04640c0f10f9d1b3e367867c987317cc2384087810e30e46dc4c7f8ff61bc2077c0ef04c131f62a880fd144d31ee02a8527200604ea63cc1c110a131d61668c7386820ada638c21707d531be1c786970d6931b615c868e8623142c3a8852b00aa115c014841f0a960c442a84c6b8246067a31cc6d50c7131a62218bea961701a458541c98392073c10c82ac810f021c61c8e6f060639ea633c01d004e04da531c0270056298c3a1845898cb04b408d8070955f0f341eb8aae98c707c402681ee8e2f040c38b477d8c7e1df41da4c618daa0ba262ec27900592ede3228bb6980b301443c4c5b81fe072a400c04d100131660718c55809a029a444c88904ba3b22629caf916321a9209ecae9027a2d22628c02b05ed313e0c58a8695c30e845704c4d88ca183a625c6430db63e8a3cdc6db0f351c3632282910e192e260968a4694ab2e244228465120e2952624caf90725311e30786a10725016622680588e9717ec3a548a18c022282622c64b0635310e014801f02690c061808deb1bae0bf46f14c418d8a103a587cb0f188238440b58d28988305940af8d10961b03cc28447f58fea) (ReplayFast.packedGroup 6 0x34463258654904b114421f882510563134159827f1f4a292a3cac5fb0d56142c2ad89f10f2a10fc31342378bf608da413c297104e33d2570c29715c1343e21f837f1899343627f8d0701a1342623d8d829a0f172c55b4c818ac2320261ec9751879094e1298632998b113c1f6427d852e3312125c27d02462b8434e824a9a071f7c5234cff81920ad44ee4cfd84a200d228ec6070a391ff63fe82d099f70ce416a4cf9887a077267bcad1026d1d0e32387428adf11142b74cf5852e33a2627c5b10c8e1d845f5811d189d15be2b783c119de143c2888b6c99e70da425b4b6d85320a2401645f98e662db22f1c4110bc617e23b3c6490ecd33be30786130d3e401a674c60f188e339e2fe85ff18993396064850699c71a1c2844b6d92ea2db2627c45f0c161a7c34c8693189d3386104855d0b46026604c854e99bf087c2e74cdd88ca182a04cc21f0131147628e86a499b32d4c8144cd78c26183422884648e87184c21e874295e317f4485481b8c0a2b4201ec36d007a191435d881b15e1335635e8c4a99a70cc41684c498aee1da4624878299a310dc4164ccf8b421b2a666c3770dba332e48384149993142c2aa41bb8a2606ea663c6dd18821a3a602c50d0b463012661c6a50d8614b2660cbed0059324e27e80d099230bb418a4c4d82663132640c5af190214b4295843b12e932062d7850f0e6625d4226853298cb1a7c3108554835b06b42974bed97da14b2629c6c90d8e1a3a627c97d0a61313608f802c989310dc4ba4ba9873a2ccc1be8ff5050e0a545d486bd0e2e20fc43d8877023e045c612483f8e2e20fa622c51510f530be12b902a984b0df47fa839d18330a5422e8b33177f03fc09b4bbb813a115a5d4c37d073a1e825d3c75f0c8611c25cfc2110fb6096a5cdc55b0f292ade2d4850b1146156c6494aaf8b922ada53ac2a30c9e292a529c5b1103d092e1258711007a312c5fa4a258b4e1cc2507c0a3185d235636f917888c71b7c46a436f873a2fbc47c828f06d2118c09682d70d8a0dbc03e47b984a21ee460849fb93f6283c4fd8aaf14a527ee53a83cd13f628925b9ce8f1b0a05847684b2f922627ba596cca100692c06285887a95ff1ccc2964af9819214121b5c36106d60342575c0c9068601f41684ae398aa0c4a032c06503e52b2e5978412957704c45994aa3894e115a4abc2b312ad2a7e1698a55059d298e16982cf00962956075807c9487031c899491f9662247a0a5c2cf02960b4a187c94b061e0b42519c21704222f3426c887c9463085c5194a1598ce0e4a290c25701a1000e001852093df000c661484f8006213a380c0030e0126760018cc08c4f000c313497d80062672255c00309550a46001829092eb000c627458f8006163a49cc00313dd1abe00186ae920f000c64047b980061ee2449c00311250cc600183309103000c624487f8006298a38bc0030e2d01c6001807090f7000c43f48778006319243ac00318a51f3e00187ce90e7000c54f486580063062232c00308c9165e001859689af000c26b463d800618f219fc003067d218600188808e27000c389485f80062efa42dc00314a9215e0018b7290ab000c580417d800605f2418c003165918ce0018632905b000c571482b80062be2413c00315d51ea600187a88e37000c38d482580062a8a3efc0030fbd208e0018a149027000c518480f800621823a1c0030e851e460018790810b000c04247e58006241a3e9c0030fa50dce00183728e57000c395471580061c520a6c0030299178e00185e28e8b000c7d540d18006034227dc00309f500b6001802c8e67000c7ce4463873a0da414784628df7192c05183188c73191431c446391f20b5c0c18414886702b4480804d0a610c261d08fe683cf15843b440cb800625d2062c19308c62042034c6fb0bb9019e0018c4c80cb2dec0fa4063887640ba010cb9b03ce04d409c810320610066001812d15fd000e0018019075200644758002803321943a280190b6208243f2874480331ccc001837700ce019403180210032209c1ce8813086601a406281370fea156c58640c580ce008400c882700060e74034813708660c2406580c504b6156c2d4879514862502034c0c500ca018c1c88b0f12fa00ec03444338006209c1ce80670196031403280630042006421981370aba20ac3fa85e704b510ce06580c500ca018c587897d0ac6096a20cc4190865019e00183a700ce018c1698875052e209a3f2c44510e91d9e14d831a8e7b191c05c4733904e000c0338063073a0b522e0c6430ca912de36f85c080d301a40328aa0895b190c39e41458d460512240c131159d066e2d18766810f309449c8165010d03362c284b68007033400185690aba2192066c0cd03350fae32486e8819b1d141d184ac80e70a3c393400380e6000c03380690c5a03343394003800621ec001819b07462092039c19b1046000c0348065090221ea001c82d0492000c30a80730e6603340658675101e21dc439883107d60f540858ba702c605843f2482d90ea000e03480630006126c2228865000620b403180690936110c06287cd0a0d20b6001806900c6126c222819b10ca208e81283a3173d000e0018733019a032c3a2885f105a0fac1ea88230492216a411c85f0c2a033403480670cf2215c33a8f6b1e0a186c7b047e580ce018c3f28d62900f))) (q (ReplayFast.packedGroup 6 0xdd447380d09bd70e743ce838f06fe044e58681129bd32df41ce85af095a2ea43edcb0d0d161f6a6f1cde30aa9379e1c782d306fe0ada5becb7d0a0137961ce82d693cb3f3c4f24de382ee152a5bec37716f937866ee83910d461a5c8614ddd81863f3c2a64d719ae22c2a5bec6dd073a11c420a469b81862df40ab43458d763fdc36186910d3617848428555166207c2110c6bd11aa08841a291089baf16b432d4da381e6196c2824d6d9fee06cc5134a419482160c6b68392993f107c7f44be18b0e368a52ccc9f02ce058470c4a2194b2288423c8be1174a375c0eb8e1e9bb71644622802c9baf38a423c8e2a9bab3f8c63e4dd38a561b243084ba798262e9a52fcfe707d9036e52f80db08252d960988b649ba30cd416b481f9b9e207c2294c478c1e311c2ff85fd0031373e2d885b308a5373632d82d6973b2e7469a4dcb8cca001c852903f044516f636285bd188137266b8842112bd044e16a8dbd113a31cc36f81129b8f26dc1238c0b06821c6a6e2d17522b9044e6df840c809f044c027495f9056257a42cc8590a5d29be2d784de94cf299c537459b890a11e476e8ebd0b3638025d3c1830729241e76f8da702c23a8a1cfc39f0dba0b1c2318415081e241c5d34d939db23ae46fd859b1b2531d61c7837f18e9131e26384b8874b0e7c7eb88d903160e923edc7db0819370e014801f026d37061be8a4710a201545df4dbf819236fa3edc8e70fb614226dfc0cf04b51dae323843d0ed5331619b8bcd07d9174605380c914090d161a28cc48227044c2e84dbd85aa31cc2074c7598ea103a6ddc20b081d2e7e20a8b9f081d36e640b807d02660e52617c6df185d36c632986ce9b43430481580a49727149c5b2c43b1b612bee2d78511205e14b421d811f00b301640654af78896140232ac6470ca90a6e1be8b3313de0a6a540c6a1086127be35086010c06257e626839092b72a0416f895e8ba3174457d461b85be258214fc38f0722014c7e6428d888a0a7c5c988630d920e34146451f9e9a3c0430d8f548537147c352426792b60a6c0b7cda107290446133816e809f044457b400d801a112c2d7864716ca27f402789ef182e29f251ac50d146a10841574db7801a1d3c08c812908c90a3614689ee9b6b00342258c17053a27ba63fcc7f173530261b98c0901a10c2614b8308824b04941c189749b67112c0cd438387060bb41e38c3718b53246015836d052219146484db180b20e4251ac50d146936be1f28c9a9b4b13bc0fe4d2f8bf630ca67cc46f19cf160c5134ca9801a1d3c632c12f023a11922f6cb8d052619242f6831490ab0a5c5b185fd0c8221147dc8cd510aa2e145234abf8d2e3494235882a94330a5c63448559a5e216a155ca1905551f7672c8da702ce3b7a3b2c6410fba21522c7c7650b1d12062558480920b112c5f547a78e9e339c0064475920a1e9c23a8abe80b31a8c02c4af18bf62bc2596c6bd165931763498c64975f156c6544b238b4a2eba334c0f10cd1246e3618b22913f17f467c43b987723172417c50f105d165e35e859685d31aa417445c38096227a102c2050b85001623f800490ff007443f4905920a2214119891a8e0f1b6c3834da180aa16fa3cdc6450f35367e15a8361059922ae4558fd89b3b089c48147e9986e1fa26cdcf5f1b1211e47ad4d998c960a3c47c87a106fe365c2df80a11b2b0c6c6ca83189b2f1bec1fb8d9586c20be26b6c6a3071235b26c8c4b91809363e355846d0a1615745134839852a20e21e0cbe50781363628588a313e2047c43d433386660b3a6bac6bb0a2621ea6b8c29500aa0e526b7c6a31adb20bc02c4d6b989a1f7c1ca4d29805211bc6944d6788de349202cc37f189a016441548f788da1aac42488f6983330647f34d65874220ac6b24511873a1a8c2888d5d8a1e032a5f2c447086e31343998be49a4f16c461448f79a4a0e747fa8391052a349a41fcd5f052e258c1c986c11aba17ec47b82b3107d359642f80270195358e14b8d5f07420e3a6b0c60116e1357e350837f07021f9416d474b888a33d214fc29f0e9520ee14a883a92af255c3994d5d85321d2a541c2551505356e11485dc9683194c5a04d59888a0fc234ac6950d3e29aa4abc2ed12ad355e74081651ae535562ae875a9a9f11145444c99886e0822251c217094515de2bb852d0aee32644ba41c39312070a6a6c0271a7b11b431e48af837a00b23fec877107d00ce7598f391ae63cf47618e3f0b0e00ca386c09d0e19145e1b68645128a091414787fc838b071428b82cb0d462d8228bc1c5055d116622c82d083872d843c24155870a145c0aa81c3021912c645784b09a731f7414b88549a671f945084d31873a348a697c385052e214407f8a46980f0e146034cc786ee0b5c16a800f06860d046634d238262286c1c88d1d888e10dc41545999a460a541438d1c837706ec2898a930b3131ae03d83a118d534b60148d298a2a289a693c71718f934963518381144d348e1c78395025a20aa68ec01910560e4268dc21f0436153268cc2df1d8131c61be8fe71a3231c422e4d1986fa3f9c38e82a6942b0dfc50a40398d5611b401c4ccb98a6332c0174d178aee1e0a47bc6ab11ed34563228945051e0db4122831b05a20b3c1d0894a989f112c62743278c920c9a65ac64519690c9e1fb831b013a0c9a689cc050ed1) (q (ReplayFast.packedGroup 6 0xa447381568cdf1a843518d0f1ba518f646186b50d8e28a4295459b871e0dfc48b8d6b072a04cc2cd82570d0e0dfc45080c9056e2a7a307c0c9056d166e58682d68acf3f8c513418b84ae252c07580c90315144606a858289b324e47f18d1a89a7033c063837a88c7072c3c244119662442c17141cf912e0f9412e81cf109622121cecdd1153d0d965a68653168902e600980b91ac61e741b2832486130c2458a4365817215ac00940b9873a02e40098365072a0e4414a814a878305b4766436586ca02e414383c1073a0a5c009831d863a2c521e0c0130b522f9428888b686cb02e4009839d1fea3f9c351869d0d2e1a841bf83c1082233dc03b8de500263fd435080b90d460dfc1ce8fe707821a5c34e841119ee01dc1b2839d0026158c47b8de6882330bc25b83690e9a12dc12885ad14fe12bc10b81f109b224920a5c563157d02e61ce801301720a5c14a814b07222afc34b88d90803157458a43b387660d0485742cd8aba10dc16643b582622c521d2c2df0cbe1df21cfc6511681052e05c814b02620a5c19280b90296004c098829705e10dd68858cdf0aa90dbe31e82b994d222820a5c14b01720a3c1b78c2501720a1c1ce8013023e35ac21b855d057211ac3c186c717ae3f943e3436f81720a1c0a58297073a2e7c36386d905722c521a2cc5d1bb50ae61ce8013023e32646b5414b81720a5c15c8013073a0d640a543059afe3b340b08e88857302e415c839d052e0a1c14a895f060a0c963d28b14860b02e415c839d052e0a1c14a895f00260bc62b48b14858f19cc31642b981720b1c14a8013005204dc21b82b9059b11ac24d42b9802602e414a80290aba04da105c0c10d4902e6009839d071e1a5c46c8d5f0172052e6988b1481730e74009814b00ee02e20a5c39d05ae0e741c7869711b20e741b28de7071e004c6af83811b1e2c5205cc38f072a004c55f855d0b7d004e10580b900260e7461782570f3a118c2b382c705820d943dc8395071e03643d985cb0295095e40b807d008e0e52105c69d0d7e004c1ce8ff507220b1c0c18bd681730e7405c418b940a0c4a05cc18b0172004c105879d074a08ae5708b148417166400f8013174e01f406480c706ea103452f83ed051e00d20c5c9b70026060c5d3839f072902e605c801320720a5c19287450d2e1a841bf8b510416062c0b985511ae2183a105c183008e33dc03e843f06ea2a9430840b9817223ac1058b3304561e7458a422b80260b1c0248ba700fa40f4206420b80262a1c03c850881730e3c0098395008e20ac1bf86970d46060c7f380b9059e1034639834107660fb4237905c8173004c07585088027004c1ce80b904a21ee425b856704161a741c782b9068a061a105c01301720e743a684b714fe375c5198013073a02e425b874d066e30bc06840b981720dbc009414780521aac67c40b980260e7405c81470dba103c20a824d0f9e200c3474147802600d41ce87da822f007c35086970d462dc42aa803f0b9e169c25a8a7a82272f7474040b986ee2c32009c39d01721a741c7828f073a02e434e838f052e0e7408986df01721a741c783911b8a36ec00980b9073a044c13581170d763fdc34c869106ca19cc0c78629027902e61ce8113028e1b7c20a82570172118c6e389dc828f0ddc05cc73d051e1cf408986df073a02e42318415048e1a6c0a383910d461a5c1c0837f0e921b7c1ce87df08de36f20a3c11301721cf4029839d08c61b7c20a82470d360a1c38b8dbd0d560b3205cc22b022602e42b38a8281730e740898391185e0d9439e83810fbe082c200826b052e0ae45de813d16660bc428280b90f521324338821b12f2051c465422b8e7a044c1ce8297082208ac22984d3017108ae115840106ca044c1ce8c2f060a159c3378ba0860b0e74089873d045610042088365052e014c1c5917504d60fbc14f813701fe0c145d483e1027a2ba45b58a671b2622142cd8d051aa2075c69f430582260e7439e822b07960a5c1a4828104d62d1454a896b060a0b7c3b187ed07691cf6089839d0e7a0e3c34b86a3072a1b7c20a8c7501860b3616687488e7b0e74089822b08223f9c3bf873d19891dfe089839d095b09ac58a44118ab62bec2d48da284570d941ce8113185e082e36f8411048e0342089c39d0182044a08bc69d07220e3c02986bf051e36841bb820b1815004e003822b04160ae40094113873a23ac5be839d022612b408b86218dba332a08bc3770227045c0898b7d161a18843bf839d1bca0a5c1478287052a13a454b8dbc8c43045c1ce846f0c420e541c883810fbd188608b8b0d073a0b3616b805307160a1c6ed862105a9045e5be8113022e1b743218405073a26dc605821110760e44351869707020b34673483b9fca377208bc113022e2df41ce883b07220e3c81c8053050e04f44f28d651bde0b545aa8c73164610347f28de093cb160c2f88f5290770e74351869707020df41bf8ce7107635945918b0d05aa227463980cf13c9045e1ce8117136e0ddc6058ba90422417c16a49e5881a0b362e78de0822f044c1ce82cd050e0a5408b839119c6206208bc6ab07161c5c43d81170b0631f2166cba90d560e741ca838f0d460e044f28ce71bc60b341b2867310310b36166840d056a2f3a533ca671afd044e5be85af095a1e741ce8de91bd60a1c0894def86ca) (ReplayFast.packedGroup 6 0x45e691883f162901e60198127024616642108117045e140c2388079033d045e01981270f46048c5f785990842007c2b5877516a611c44aa8116824f25240198599024e0e3c0ea8599052e108410541d58842075435d84ba824f1a5c69280330b32108450d8949024e357c178420b94362c52093c0330b32108450d85110cda1a5c53540338066049c2b68c2283ab1aa449f4127824e00cc80b830881cb039418a4137827a1eda093c033024e04dc2bf8b0503a904de0198839026e082c14b876b1ac904de0198127026e02e41f2820b1ac62f0414b8395071e1a5c3508a5b043a08e633688f1196d08764318b85083e29aa105c127006615fc0eac033024e2c5409bc573026d05165178a1307a20f544ff413782560512093c127026e308a0e4cc7712b62c420d3c6011fee29aa0d2c2d7066a0b4a09bc1270ada00ca093c1371066049a0b7c8f116b22b3453b8a44824f00cc09381371ac62c52093c38f0d4204dc4a8838f06fe00cc1ca8127026e2c54280876b10bd04de019812b17860e4414382950d461a5c1c08d6b026e158442c8b0b0aa208742a54137905e168c11c81c88267355c79d405991962294466888b0f86233a019c03306b20162056c2e1098e0a0a02cc0ad052e016458a40cb8452089c56040ad80b200cc1c7816f0d420d64037c2db1629016602c806f052a0a1c01980ad0722313439984370f06018c2358c7d0d2612ec21840ad8716347442c40a5917608b4456406f80660e3c02c839502662afa02cc55d0067082c019837d166610447f382950d7a02e40528059026e370c07f878516c2032a02cc0331fce0a1c1be87a1017201bc638836700b101be0198b33023e3f9c143837d00de16a405282950e6614ac6268dc900c602e45e686f108c50296019837d16663f9c14a87a1014a04dc07f845c80b30b5467f8b54806701bc02c829b00660a3c13381a5162900ce14d806f034e0e4434b80330dae1ad2019c1a707220e5414a83810d2e1a8c14b829b00b200cc2748a26806702e40d38395052e0e4414a882b0d3a0a6c03780ad189600cc58788c280670e441c086970d460f94598820f079e289c3f08a5b006502b605c829715d20f9417a8b0f112e221434b80ad155e1ecc09e8c5905ca07546c48483053d0bd61c080b902ae033c26980ad1139032e3d98fd90a9a032c2c88fe2853f3d646c284851ec90a6e02c806f0536099c256420f841e1a6a14dc06f0be601bc13581a707220e041ca8287052a00b435086970d3a1a8c14b805900de02e414f853d02ae0a6c06784531896134c535889c853f25e4461429b966214f45b484310126132425d41a7834e09ac03741d78d76333a0d3c05901720f940d382970b7e05bc5c888630cda06d652d88f11e81069e02c8b14834b1b5c637405980de029402c8145828a0e4202cc0a500de16a408f81b50a5601640eb81a70186069465541a780de16a4052811f036a14ac0d381d79a1e1c920dac6a31ab9069e08f80a500de09ac5cd8059034e020468386db1799016621d8058814b156c037c06f051e02943d0869d0d460df434b818b171e366428040a580de1e8434e828f0d460df434b818b06fe23e40998c4d014a0dfc056839c834b211c60240ad8d2e359a052c06f11f21e8434e828f0d460df434b818b171e14942af87a10d3a02e43708fc90a0101be056806f06fa3062037c0ad00de02941c8869701721adc0d240a5950e02e4052849f034b17c41f28f3b116a2222052c0b907ca09740d287f5112e02940cc8bc11faa06d414a81370c0a1aa456841b5871e16fc35186970702007c2b340a58be232ba037c0ad036a0e541c8820b052a20ac1c085110172075c037829f014a45d4064868705350a7e12e82f5053e25e217ac3e504ba225c4258882853f14440ab80cf089e134c14dc8a11139075e2888500836b2c9c0568511034a02e42c18bc107ca09740da8897039f097423a8c30836b0f9447a8c26834b02e414f80810716134c16b40ad817209740e780ad06fa3f9c5998c71052e10440648db9034a127c0d3c7f51185069605c837d18e23f9c0648db906ce0a1c14d8b5505a902b605681a5072a0e4442c82950d461a5c1c08a29105506960e780ad093e02e41f2825d023e04cc0d2910d014a3fbc064815705ea1fd444b888b110e229445d88ad11960b7c1168ec0834b04cc08f81cf015a127c05c825d150e06940da8287052e1f7c3998063034d06d6543811f093e0e3c6e6866f0b5e069e4618b5302ae1fd2056c0b9039e09743388287052e0a544af8029015a0e444178697204e230c5a98157041625e2056c671052a073c0d380ad09ee02920d3c5250ce20e2c143829512be0a5c0e780b904ba2a1c0d2865b034e0f9463088f50c79069e0148157188a033c44e41a587ca06640d281b5034e075c20b4671839e082c1c783950d3a14946e6463d984e230a0e7c0b9039e31c42cdc0c90a110a6e35e86ab0535073e0e7820b81da095a0e7c59b050e0a544af81cf00520a1c14a8733052e02e412e86710fea18f435488c2839f166c143829512be00a439982970172097439e820b105e25e405681cf0b46066c41881c8841702e42cd8297050e0a5439e820b0d561d12105c59b071602e414b8287052a1cf4399820b0e8b157c12e8305918604f4182420b93de082a39ec95f0ce3))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc0ccc2d112a606641534191832219ca12cc25902da058c69542599a8e05947324257856a01743f4424f88da1a540bc423d8d2e11b4692419993c21b9a020c0330746010409e866d11e233aa0c4c8a316290296113810a8083010401983a1074602944a582c3031216b411e81f5049e01f40258198847b011c03e8687045f21dc5254189817200cc1d183a1014a0b241618189148e296c1f2894b0726329c22786870dea09644258920831300cc0c480a48333120458a40a5814a0724020803307420e8c05c86ab1146156c28589f118fa0e2408f819884572b1451e83d5169906de1b582d0833306dc1f28a5b033236320dbc41f1fd2203a0a4c2b305a102960208b9b039102161b28b4880b33a6475084791a6d01160c48a46808300cc1d180410172011401983a301721b8402c88210a01016605c803307420e8c020805880e70294443405984ba04f433688f108ea3b92020c0330746010416482c300b22c54393848100e6052202cc0b900660e8c1d080410592016411e407380962c2a02cc37d148e011c03e80c70f0a0ed407f80c71aea072a020c033074602e437083a1039208ac1f2822f026212042d88a53123e296c0cc86cb0082244c2a9864d00e6320c02c81f303ea23ec106836a80b30a3c01983a1013a0c3c15c802c808316c41d180b90dc2066436583a10d5612ac24081310e6e29046b78fc909ba02148b48041036e09843438059168a2a544b582df1c6e39f40ae8d68849729645ce8d1e845f02e411583e500660e8c1d0822e847b0f94117ca5b039d08ae1be86bd039200cc1d180b91866180c3008c4d03aa291c147845d0342071c10ccb35164a2b1451e8759169907566268d02839300cc1d18b148377366c0dd8d8108fe3d5a0ddc48508ee360a0a5c04b00f9011633683e5008901be54a82df12d5011652d813680670114135806f052e00cc03cc829162901be01980450b5a01e436d838f0d3a234434b8c4b0d460e54096824b00de12ec0a5838f0d460dfc3508395025a2b9c22981bb03aa11bc2cc407983923f9c14b80331576011418e807884173d4c76681631d1101e603c81c906fa3f9c59980330f46104405c8045143a0a5c3d08c710192095c13583048393011413580790cda02e40dac3e5036906ee0d28a9f0c1e095a0c8cbd51015062e237836e80f300cc2cc88a1177a0d0c339406f8de217242cc84270dee06ea022c04506fa00cc3d08034808b00cc2cc806f008a0a3c1b6894506760b3a022c06f008a01e421c89f880f300cc05c83e5008a00ac17b80791a46072203cc04501720d6452d404580de01143d0894519063452022c0b9006601bc0c581fd15d201e452d801f07ca086420f842311422c546e781310a5a2e4c022820b1ed63d8423f8d8a808b01140c8418ba04e062c34b83fe8433286c4fc8b150317127c813818b0a21082e5a68b3f0cbe2d1208bca9d155501be01580b907ca00cc037811718a2227c1058b650455082e0378033041602e41f2889f0056045c50d8c510391082e037889f0415069e58e861b1509045e1478d9680df01bc235811683171a5c3d14117834e01bc215841f05b600cc50d80b907ca045c00384290056082c10c87a1051e2fbc0c5421987ca0bdc0e4420b817223d20d3c46f00df01bc019821906b200a401587e51a462c52037c0b907ca01bc003803300f20864212820b045e209c5e08ae114b623c40d3422f806602e41f2806f000e08646e78453026223e432686cb061a1b82105c0b90bd6206439286e10f421934105421980de00ac01980b9143608643d0838f05ee0a5c1f2822b91ea072210cc6a31501069e2c185f11ecd01be03783590a01062e34b818b034901be0198421143610bc037414781da141a03cc0330b3200cc03c802b083e0ec450d8147034e127c81386970d4e0e445798677092233ea0d3c46b03fa2c520a3c07908de19b208bc4270b3101e605c83e5006601e408b8007028e190c0d341478066051c33686a70cda16643008a6a828f045c019866d0432051c3d1821d8d2e1a845354147806601e45b28599084610d40a34219806635842cc411780f200cc08b8219054a1a448134219806616642108a1b045600cc05c80790b32108450d8a5b022e086450c8b148433190c1f285830be232c40d3c6851f4d045e01980b90b3212d401486730cda1a1c2278343022e086435381a6843302e437089ed1f4d045e0e885b3099e21f45ab806480f3045c06a811706b201e2107ca9115860f3451d4079822e2f0403c8033041e16646b0866c841f0c342294127819219d208bc079017200cc08b87a315c22fbc35186a1024e083c03d8c6b047a1a246478712841f207c0ea420b9b9e1b2a093c1170ad600cc08b8ae10f4601e409386a10d4607562188598824f406422941178066045c529883300660e541c7811b0d461a5c513412386720dea08bc0790066166401581170f420a3c35186a115ce10c42c18497034a367c5c78672822f00cc09181271a46045c24b89f91629045e01981271a46045c01588330349049e08b801f005200cc05c85830262286c2d884ab0722075453d86970aaa2bcc10c913304c207d208bc1230066180408b812683ab083c0ab8a4312a9049e05c803314b60f942c186ab03fa04c457385b10c5e247c15e81131185048e33680330a02) (q (ReplayFast.packedGroup 6 0x1af40cc85a30cb50666020846316c23f8c2a640d9848a03620c8cb550322334a022c2c9008905be45680cb121101de1be86bd003201dc0b7828f0e1a0a943fe8a4682df01dc00c8b670d06006405c837d04ae01dc01a8cd5006605bc1c68bbd043905be1178a4680ef00640b78077051e0db43228a470636062e27e84ef18a901de0b7801906fa1af401983a10172095c0c5866b0fd21c748068c3300ed062e0b780b906fa095c2344077948e0df450a885103222efc198807682df00641be86bd00660e840b7818b051e0db4322831b148e252c02682d10c46281c30f895719ed062e05c837d003205bc33587e900660e8435e871d05e640346198a1482df02e400c803307420df402086bd02de0a3c1b68645128a0a94523831b05d6252c026880105a2213c5b0834482df0df435e816f1b1a062a0c8c0cf05e630da0c5c01902de00cc1d18855162905be05c837d04ae05bc0c88033074602e400c837d04ae18b41d080410d7a1aac2858d2f03160ff429a81a10e6a08620c8c0b900660e841d1801906fa095c020858303170df43558bbd149623fc34f860316c20ff419885cf038e1f7c0168a47008e0b420b7c0190c5a02e401983a106fa01041d187e11fee292c2138cd50b4a144c3498603038622ac3fc81d4810b08cc034401980660e8c05c8019052e02145ad8ad7149a2d7c0b78aa7031623c453b87ef0fee1de41ad8ac70afa25ea0c5caa7149a17ec5c6897b158e1dec1ab83c90fee2e6453a8ad482df064400c8297148e0df401983a30172021456b8b5f149a0e844668b5b0cda23c453b87ef0f9605bc54d823c82df29dc3fb835b0fde1f2c1ea8b5b12f618fc45982d907e6089c1e382fd05fe24b40f18dd882370a5c63486490b1e0fc45ff884108921a7c3498d950ba20392062c973080d021605c808500660e8c06288f107ca296c3368cb6818b00640b78827017200cc1d1808514b62e3414d80c5023625841a783f30f1e1be4340416f817200cc1d1808514b60f9411c808500320a5c01983a1074602e42fd8863171a209452d83e5142a0bdc0d38c768237194c58e40c595a6062c32983d2810b00cc1d18019052e02140628827023631a42c7816f11e22c841be8b1b162e1b443f787f70f960d6c4b2897712ba14dc26182d9094a0f1c0e0896682df006414b858f04cd046e00c80c5104e00cc1d18b2100660e8c062819911e2006414b8b89148e046c232882706fa05bc324823d01be0b643b381e305c60f2c36887ef0f962c6c29b8b1c82df02e401983a300320a5c04280c5104e066462388f10cda05bc58b82971712291c08d882706fa0e8c3a1887f170a1b3c5aa8c791062107c31a861704572bd456e84a515c905be522816f12e20f542ec419980320a5c523811b104e2e241be86bd049e218a062c019052e0664062826100660e8c59040c5810a00cc1d083a30332233c497822716ba064457e88f116b218d4062897f047a0b6431f87cb0fb230520ccc019052e08ac0cc8261888a33a20ccc22b04c200640428297148e0df401983a1074628541418b5508920662130c019052e291c1be8033074202e45c6828d04ae0982115c08500320a5c523837d017200cc1d083a3032223c413e8055050610fc48b81d5054a0a5414f83d5144623bc31a822a853f1b4436787f70c6a0d6c14f429582de25bc14a42a585da08f214fc8b1144636744884295919229146ce892685072efc17183c707960b6458d84070fde1fdc3e5835b0a6e29244658d9d125509f600c8cf5006606441be8019052e0e8450a8b55033300cc1d08019052e2854523837d01720b6c7dc869f0d2619241fe8bbf008e06620c8c01906fa02e42fd8b8d04ae06445254085817200cc00c83a3010a209c55a4085817200cc1d18ad3010a2b6c00c8297148e0df41d0827d155a0a0c3a58a1516aa0982141c653052e291c1be8649047a216c16c80ff17b21bbc171427d817200cc1d18ad3010a2b3456d865306fa18d436783cb054e0b645ec87cb0fb22132042c019052e291c1be8863171a015404288270236099c35e824f988a1152042c0b900660e8c00c8b8d12b20a5c13e8a4718022ac4484808b15b62b4c329837d03222f2a00cc0b900660e8c00c866d11e202141f28a5b196d021601983a3169200cc1d18b4d017200cc1d18085047a0b645628b45147a2ae48388bd8847b0a3c523837d01721fa41e380c906c202d418981e318a908ae11e889b0456250a11ec3d51552042c3f982270df22044445422b844e031210eca47052a0a1c1be80b90fbe215c0de89e10f0a02a452e40d985621fa2020cb3110cd0066141828f00821aac2368849043a0e4c00c80d8843b11b410e40d980820a0c147829f01b2158c2ae846d006608ac15f833b0c4a02d4400422b80660e8c05c86e10d56212414783a10c5e18b434f844f0d0e002404088ab058e173c1b08c0f15c5036623686ab109200cc1d0824f1a5a08f41c9822b189a036214fc04105060a3c01983a307420df452384110802093a0c5cad3143e25645638a64825b1c743f44019825a046c0c58018853725fc5558b5f15b6294458486fc850702e401983a3010901de03b82d084571aac2368c7d0936015438b4085810a08ac5a4896b147a2d3456285d914ed099e05c837d04ae291c08d812d1a7909866338851177e) (ReplayFast.packedGroup 6 0x1f0407f82930e8501960328345014616cc324829310820c3c6ca81150ee50d1621e85fd121d019605185b30c920d1400c834b0052007c21e8c89157a3f042f9842d0d7a253c032434b868a028c3248fc106962c621a2c4390862227c1a2443181e210c21a2c30f097e0d143348a92887316cc6d28389183910d635e872f206d10c655e84430a110d1e2528346885f2dd4365442b85d60c5a214c5bb0fd5109e00c89e8865b13147d68a3f0a02154c2298913065a1e02212c8c1117e1fac46244238bca26ca210c0190621106e2938b788823129466d42b1856209dc3f44087810e0962203c6d515121904249876e880300644df43ff803226a21fdc9c50c6a26921f9c019138d0fa64cb89d7069e24d21ebc99b112208cc4e943d3803a2f421e8c3a9079f00644f143cd88ca0772102c58704090e661cc87f10da50f26285855f0d5221bc04f843f1ba9068e29a81a2876f00644d743b5906e2bba1d2c3770c4229e21d1cac707ae0f4a14ecafd155a0f44539428b853a0a2c016422387ae2a12071c0e304450e8650885fd09710e762a8854d0a263ef21cdcd7d0b0e34ea0b2c16302ca35421b2c36508ee12146a54393874e1eb21c4c69917fd0e061f2800686ff208c3c240dd88da1aac63e400581ba0c84002437d87761f421b7cb2918760dbc4ef81691a410dbe61d8cad1a15096612c8b7286cb3b5423f8d48810f021c2a1436194ae32cc0b5815f1a550c160fa830503e50d5e0648502860705b40b18bab17a60c0c6784333a2d20cca1a2c36905260fda19fc46106731b1c20a4337804e006c1504147828e1eba19ac5150b9e155218ec4450352182a187c841005a0a743a143098d3e106c3994305841a03ba17fc2d90a6d0bde2ad8c3e85eb2664119888e85e316cc0a042df8cb22d1a16dc66d11e23cd2163caa5062d0ae6621882e854f0d7c3af429f8aba0a7c14342a58b6204bc5468ace853f04bc2238ace82fb1cdc0be429b80c620b4226812f0a65048e0938122852f3244016429594fa29ba147c0530541008e1768022851b033c33b428799a2135a141c7330aed09f634682d684cf09cc0164261a2aa0fb212bcb310a9d093e19f8b96812303f4048423d874e0da4479423981da14120c8c6df0322104a11ac5a31469019e00e806680c7143c031422f8e8e1e1a10ec6bb1fee1ddc0038cdf0d7e1b0c29a86bd066e0fa41fd85e28433142c670420f80322fda101c33915d5013600c82348043013401041d7886e170a0eac6590cf9073e36e8b2c839303b428141c38a1615844ce41b195e22d8a0d4c69f18ca2b3a0d3cd130ed21e0c2108d90833309442d689228323091c29040af86d202ba075c0eb0635062e2f98ecc8313054c5d0416f8d56165a0aec6db03ad03de0638506817b03dc05e8196828f2c0c59284a51689050e3228c08801b36cc006412d966a24841168ac4823703cc281411788ca34ca065c147093502e62d98cbc814f1114677406f80de2d1203cc02d0e2e03f42a74041970e388c6a1815d1cc100ce4fe804d14f900660198079052e00645b186991856010408d8d14806702e401983a30082006403c829714b62d8c3508641108a30ac54483e507420bdc69c80a70db613cc48080cb022e25fc4978b09160e022c6ef4117825a045c0a188ef1492291411388d28287050c0c4892b074a249a0a1c9430312236a08bca0b11fa045c2eb412d914a222c46582df18ed032e52d8959159a2b4c56d83a514c9029e01983a30172006403c8641108a010417b8a5b07ca0e8412e80a7019630c411982271239032e12e895915a629940b78d18814f229444588cf115a22ec05382df119501e601983a3169a00cc065812d074601e2096c033074628f40c5812d006601040a180ca8313089c1fa83ab0f1616dc3bc8bdb156e069a0a1c3a3152a248411383b7075606840d485b7164a168439840cb817200cc1d1804114b600641d0812d02862ce406582d9128a2c220a1c03307462cd40c4812d017200cc1d1804114b60f941d081cf031628f411983f50f123e843c683c90f161de40e983b707562f6c5cc875314ee0e6c0d082030b6e050c0d8873918ae25b432f8a2509d5062e01983a30742230a0c4c0330746010454a412d817200cc1d18ac481972aac4678a5104661b8c7cd40a7910e226c2598ad880ef083c5018a16808b032c0b782331239010605c804500ee00644a28245051e19141b6831b148e00cc1d0837d0082029c0f1878516c206241688b270941029e022828f148e0064322836d063601340968cd509fe029a096c045003201dc28b812d0b720626022801900ee3452096c045051e291c00c864506da0c6c026807706fa00cc1d083a30172370c5df82e30316160c26c404586fa0064022812d052e1d92096c045006a20a40e44045803200cc1d08045025a0a5c5448d4f142a3702096c019008a01dc01983a1074602e427c8b4508ea2cfc51e8b4d158a197c45940d98f0a346c171404580ee0df400c8033008a036414b8641108a064206cc033008a0e8c06c812d071a0622096c01919aa01dc1be80330742064450a85531735036601983a301720e841be804101b20e34143845d025a06840648503162a20bc0ea8c070431036601980b90032011403b837d0d7a0e845238191142a036416881990a4a196a0ccc02b004e))) (q (ReplayFast.packedGroup 6 0x63a09dcd55088e00b2080cbbb159d03ae13e842681d310343704073929603ac03e404792f2118a022c48b092e2ed2017c04500e5008e48381650871007601180348017002c00c802f003a2f9c3d289c6803b00643d2802f0016012c00e80e900fa11044e3401d803a0acc00582c1058600643d28339008d00be00e800b05820b0c00c82bd056a0acc09d802f02021b246208aa5146233f41f6410182021e944b18b14805f007416082c30032002c15987a502f2011c0178449067105e600e82b300160b0416180190f4a30bc023833f138d04ee09d81010bda0c9209dc7a50275011e02389c682771ffc4e386c9008d040e3558d28820316c4023401d83ae040400e800b05820b0c15e87a5108a2a94074807d014e0cc2080c24500160b0416182bd18e60adc207802f102a0d0c0238bc70f4a109c4b08b1f1642196477a8f2305fa3ca2023c53300962bfa005c0190f4a27dc16182c10032040420a86df022a040416082c300320ce420683cb22161e944c582a30f4a0e6402385b70b7615344e6800b0a262fa44a74101808e006408081030a1604ea080c2c1058600640c180210186040415e87a5040222f40138179048a2d5415b8c7306260d0c40a8961145a2c7c5908223078a109c32c8f248403060c15e80a703af00643d289e28203011c16082c300321a8c13b810102760e1c09a894f0f2208040eb82870305075e0238101027604d42d8840d06fa075c230430b84e209bc185900084c7098c5f687570a5912b631982e2887334d40b68e6a883315646ad43d987b2310c7f143d9848604e21d7c1070b210ca6189833b05a10ae600c89f2853b006408a422b853a08aa121c50b18f902de21c8e5e811f354c65f8e6c80af015c026405b8032264201dc019138100de7be82430a16118c15c84c10f7e40bc5438dad006e023c7c5841900760ca4069805a811f090c3df8a871b5a142c8178ced0a7a3aa40b08ee51eaa1a2c2e086dd014100ee01b84c108321e5c3cc87ab0e1e167c1ec80b709ce3e3c7ca84cb0a723824754808f02c2074c01d8ee48573090c23183570a022d4c15c8dad01a2142c07980f118a63b94298816101023aa215cc0ed01a1090e2c185f11f2506261218188814300641d74033814216bc15c800d089600ca0d3c50d2062069a255c3890ca911ae2d68a0c879308bc1e4436586ca11aa03bc6d700ed11a623484b8886b1aec21a429b8b620a6a216c0f10859129e2fd8bfc80cf009c033437d842e0df209bc66d026d128635d8dca84332e6c10c438b871619ba24fc5d509371b1c2e24491915e2142242c641108a0a4c49d89e71b29101e2b887a483b71b5465a82931942076a1f4c8410c72002440241d5990a2e5a08ac9d907d2274408a83690b2a0a4c5d9411593a204544e98b8d07d104560ea89d113b218541f4811513ae18d44d385f50909045614986390daa101c57981150a0507564ec89db0922275c4cb898715521fcc37c81d4892330d422143e98922275c4ec849b03d6265c1f48311130e08944ed449b93b212444e986a91252265c1f4849113ae261c06289da8923110c61a89d8863b190418e81fc853f142c14f4485888619e44ec89d1045e1402241c5f30d1503d672c8f331b4e381c7b280f51dbd12067f180fb0bfa284223bc5af1b6911b613d831883b732d41b68407064d01de36c807681eb076c07a446b9dba3b6423c8d5088d3028425f4463803210ba230c94b030607c2217c461085e118c44a888d0abe223c61f850088c71f3444a4461912a2234117888e885f223461a8894872b129c24e415d829e205c30940059ec63cac6c28f5d1e061384002406d8c820574036422b95ea08ac2618afc86630e544e3406d8f9a0064198806d0db6271c2d4872c885700644d8440594b60dfa198c64109e61b6c198868f09fe177c0a6842e8663172c198427d8622197c4fb406d8c8213cc3f386410db63f0413e806d0eee1a3a1bfcf3b1e6e11f46b943738bfa18421b1ca89029e0b5a13ec64102ba1b6c27985ef085d066e0cd848708fa3d7a0cdcd091b1102d61f0841281430dcc00c80b506fe066c36e86d5014204a4023883d075e09f2050c0b50db60dfc05080350c860d8c14a437f86e602d422580190ea90dce05a86d507e50d8e05a86dd004a173425a898906fd0d161378362852f1aa44f1417782ee0d120e2c063198102d632184048143006423182970b4a10ac0e28373016a028423081c70d76217414880a306e602d414289c719020ae2231c2970b4a10ac0e2809b05d60342230c6570d46300c38042978c86169435d86cb06da0a5c25a86430522115618d8bc701420bb40164297852e164c1c28b61078e0bac427429788aa16943fc82ad0a3210ac0508296885716940e286430d76196c215884e88ab006401243a58c820e92229c719062d113e21f8b6c889b00ac00f82a0889308445fd4443803226f221ccc8b1a8110c6007834318d9081662f861d0a3d076652d8ec281f303e40ec8204877b0ef487e442d8bce140a20dc4d10a0616a422943fb827204d4081852a8697156c09c434581fa106a02dc70900b503161ea80c4861f227c5b68742822b19241c4829317d624142fa8065196a2e34365811509b60d2418c80191382271416c89c30ca214dc3e587d907f619fa08ac6cb09b60c6a032c065141e) (q (ReplayFast.packedGroup 6 0xfc3458a0e807f01ec2ad85008053060c03e80e103e1009600e8009203216c403d850b0d7a00942ad85270052028452d8dae80531aec3488a9900520dd400384bb141e02e411f80c3066900a635d8ff7157a140a012c6bb0d2231f46b68007207e442c5c5854f043a05342ed401d803a1afc2e2401d90de40642d885d50a161aa42af8c7d083e04741868009054a01ec016810d12fa09ec37d8395094e0f22004d0190b62142c598801d025e04740f181df0012157c354886f0aa2246c20f8125005a25f4362846c8013007409881e3023a04bc80c807b0a16009400486ab00e200a452a80c11866010c1c3827104f60c6432489e2805300740f181df004a04bc08e800900e200a401f80470d7a296c64d4047803a04bc08e80710d5604c40f1850b1866010c1c382711971010e09786ab20322cc40e081b9104634a4237855b066900fe82383e5077630ca014c40d154a114a004c02917360094004801d03be047403d88e70a022c3481b89151a221c640744029804a002400e81df20322cc403d8527005204f410584628053007408e8649087e0a2c66b4025801200740ef81e3023a04bc80c8b3100f602841b484a9004a156c5cd8c7f1822235448d837d150e16dc580813d00461092012d019014201ec1b48009004a24542804025a032028400e81e300f612a41b4800903be0474598871908261b1435f84f101c60a4415d82c9004a0efc280843b157a00a41a8403788761402014cbbd0cda04f408e90190b62142c28081c5087614ec0148037076a2bf2014c1bb06ca19b447882db00b23c5c1ee8dac804b01ec17c80c90b5500261b6801d023a00a4322813103c604bc80c80e3062e00b41f180430d7e1b6c36a80a1008e00fc0128008808f007432281e3023a038c18b802907c6010c03d82fb20321b5405086db0d7e0f8c097811d005a04c40ef81e3166200241df87b516aa317c0238af313b9011e0508679008e01fc7458ecf072e017a03fc4270142186476680a1181a017e50f889b046628e2023c05f1d0237b479c8f271d863d040fd807f01ae0c842729050801330840048a5b0f6a03ac7a040438dd210d400340298b622edc36e8371176202f200ec8a3008600740148047176e1b741b881cf01790276132807d01c207d2023c01d105e01ec4518500803b01ec2858acf0b6217544518047003a115c0fe8500803b010c00e83690a162b3c2d8809d106a012c194404780860da402187c1047e142c39b80a30c9624540718719005a06fc12780470366001a023c07b049a16aa00ec0430b62142c35e81bd003a192c39b80a30f8221cc20580e2803b06f435e8043114616c403d850b008e0274080802d0c920a2c176801d08060c52023c04306d206f402382910635011e2d885d51146010c0e781c10c92051a021c50b0b62228c80c8b3100f6011c02186bd022604ec0808b7e8277228c80c85b10a16192c051817d060a038a021c5b10baa406405088a307ca296c64d81130086192c05187c1060a15948518914822716c42ea88a300f60fac0fe86e080870f942d885d5203202842858acf03a601ec17d84570202012c6f681130085011e2d885d5203202844518b31105e2dfc0f0894b008d0496688807b141a0ba200fc5610a16007c5f681c30d920f6a072c0a104ba00bc61640e3a3420c6a05ecb7b159502be1f281d880f701ec05780b7888a0f3a03dc0af00f6157428586a9012a1b1c40e848918f902ce30c80b6815f0824363809507e20f3a03dc07b059a02bc104901900f61b240598d550232345c0e1829107061162059c0af173616e41b68842815f02cc21b850b183e02bc0958880815f111414b850b203216e405e80b3088a307c057827b01ca1b142e289e2817b10dc61e80b301c610dc2858c1f203216e4364852901ca04ec05e86c91b2a0be406481f8817b05442858c1f203216e42ae881302aa02f41b5831a8167038c21b850b183e40642ae80b31026218443286ed04de04940c385f902aa173c7db40b3815e10dc222850b183e15742dc80b304e600b40a88473176902ce80c855d034e06240a881190c6202cc0e681e9041a122c0cb4189886e0a42086c02d1046300a071d0190aba16e40718d1b021a062421b855d01c6346c086818f0256157468d84370a16307c80c85b912ea208c17680e50d8a06dc7f9839313c226d464e41b794e209fc12982b0831f142c60f90190b72207436480e50e320ee419e83ed05da2dbc016418da07a0f9425784670fa60b1a0c3c30b005904360718437021a061c0f481510521061e0f388a30aba346c2e7410d886e0432071c4370aba122c0c380e30422086c0cb810d82320a42071c187091610dc142850b183e40642ae85b90bf231241418975005a173c0a88c1b0f66065c08680e3031a0ef445441878b7240640c38189086e142c60f8823031e0a0c4ba802d0d92054408683bd01c9063e2dc850b183e10dc411848b0fc202bc01382ed078e26b42a081b6831340f425784670fa60c4a0c3c5b909161f8421b855d0422087c10d8735032e04940c483e4815f15742dc86bd0d761b0c10484370cca001c1f280af203230f411e86bb0cca001c35e84a104da12bc0c3848b1a3502be2ae86bd0b721aec36182090cca001c1f286910a161a7434c8cc301ba40cc05741798dba32820b2cca30592) (ReplayFast.packedGroup 6 0x2e43208031051a1d7a018c0310172190436a806d051a1a3c05e8557069216dc2b6855f085e110c1fc80b4817300c436a864104d2068c47240ad806201b42e740898daa01b4320850302362cda018c03106f20d9c32086d5017a1aa42b488e901be1a7c1628a8b0bfa3f8c2aa80890172184c89a864100621b5405e856d0ad2157c47480df058a1aa434f8a8b0bfa3f8c2aa8b31015a006430981770d3207b4036864108b613442da40bd8ede0b1435c40318daa19041248031093203b4406815c806300c412486410daa1234422868f07620b4405e889f1fc617ec036823705aa0ea414c83ad0aae05bc06c40bd8532123405e81ab090102f6246855f0af500c632080bd0cba12e412480bd01aa131401840d589de124c1d040bd8daa025432086d5117202f4018c6d50c821a3c12488b901aa0ea41d680d70c1617f4350869f0172184c1a2806d0d5a155c33c855f0aaa2cc405680db09ee00c45b380d9828a0362018cb3110d2199c1e3859d006227ec5108416806306ec018884b1219036e32086d5117201b45a740d988c602d40428442817b190436a868f15da02f206bc28d227d035636a82d508620b5a05ec2490c821b54249868f00da0d7c268885c80ff1f740b6807e806337dc6c380311ed102e600883e880a300440ea880506da0a4c242833b041e0024193401180a200443248b61127620141b6829305d60c6c0a189e680a31a845ff40118d7a21040ea8649171a076c49d880506da2ffc14982450d3e1a4c2fe820f062a0c6c7f182eb00a215540088104816b00644c9409f88be25d42ff809d8c16000c306409980da072202bc27300ae0a3c297409792f20654231407f82d638c2038c019139901be00c89ce80bf1f5425c405d8b4a0502025c0cf07c206e405a81ef03e2107418382a8809326e4471808b126d011e1c68c430cce014c014804302720f4c399900907f61b1c02386930a9e012410c804a80b3023c0b1816d1a6d012e52780a0809336fc38a40478bf6242a021c029071a0f4c02981390e66199c62185270896010c34886bb097a02640034043871a04e4303802900a604d456884450c12112c35580a1054e00fe2228af6805301b4164803f0c1200a4021403f871a04e42d483d300a61ccc01f852a80530aec0144043871a04e42d48941014100fe1c6834a80531a4434c89ed0c5623c411d401d8e0a11a2005c1590016007440a83e107be1d04078825b039e324c1d2851106490076005881507c20f7c38d400b803a00a41bb86dd02b2002c3478c410b7a33fc24787d6801700741bb802911260564335814f01da06ac068800b059e27740248d4d0541002e0148159029e03b406a837700161264593894b00fa006c01f840d01b6085c46388e2807f091c0c08c38805300741bb82d5056a16f43af8ccd10290076663837702b2007401482cf0932002a014c0d5003a109c15e848f040a40cc40a401d82b200746098740803b05644a58893003a03541bb836312d601bc476401d80ba0cca002c01d0ab6001461f8b9b00f631fc036843f13e2228c004850b179a2ebc11c8c5b010205d4014870b00b2109c4098405045500a65c68fb4803b00142ad8c3f173631fc33280250c923efa002c00509e600145cd84c5003a001426a8b9a803b0094002864b1f7e0072012c6bd070100762d4800918fe27c44518b9b0ab601ec2858baf03fe079437686bf000a018c325807b0a16071408683e514b604dc355827308d90016002800900f6007406180250a4e007c197854c804b001400e80091736009412e401d803a00a4002401d800a002403d8c2d007e149c4898529003e1cfc021804b00b200740238ae8803b1bc400e405993c2141200ecbcd03960072023c3e514b6011a025c79b0e0e0e02023c23906fd010e004812c807f30b40048b9b0259007e20f849c800b002445180050ac20392002c07b0a161d6c01f80050085007603089e2800b01ec3ad89130a16002400e88a30ed200fc5a981570396154c2968665008e05fc0bd8005083e115c1b5801e800b154c2a5870b0d2e1e141f28ae908360d5c07982b714b6066c00280f4808f1d6c3b4866500f6244c004801d114600fc5a9815719b201ec3ad891300121da40e5850b118e067c02581ad083e152c34b8785031a105c7598f3b1d863cf479c8e3f1bda174c27180f88087153464f854e807f01ec45187691f7a140a00ec00910020072014c0a1004b04ac4f1401d914601ec0738502801300242d8802503e6025c051807b2032142c56781ef114608d4332801d00521e7c204800719421402014c5b1004a142c03d800903e6028c00e9019013e0a94567809d114603040bc8500803b142c0128acf001216c40f980a300f6406404f82a5013a228c00e80a1123e2b24060811302022754550839113c50096023803f00f616c480c80090a160a94014801d004a028423183e514b63cec6b9813302da030c0574025808601ec2d88009004a2a642d540478a1600fc4a6811d00120a9480c85b1008e2a64086850b129a406408e841f144e1a5c2564047821a107c513869701b1010e285803f129a01ec2d8901900120a9401480250262047400e81790f3602844d88043021a018c20f8a270d2e2d4c3c2404387ca296c79d8d73090e3cfa01fc131007e007403d81fd13c500fe2ad800900f6)))) (q (q (ReplayFast.packedGroup 6 0x3c44e340ab985e00cc25b8a610032019405580491771025e00c8936811f29841f94033811a298400c89c700320ddc1b480330b5215bc5cd844b1b45023653083ce80eb298404683f2808336ac5f08d3e807f101c032403784f22a7a015c49f0b8a1afc33040258fc20092003c07500061a9c5f18007006200fa003c00700060154020850b00ea1a9c0478be3091211cc2af88530b8a0c34004829b161a1afc02b8148800f000c02a8075000e1abc24f400780060154020850b00ea1a9c0478be30c5218bc0158853006e20b42ba88e7000e025c3524037886e00da04bc5b1005a20b40848ad10aea120c06584d503d900ae015827904ea09b42e386e503ed015602a80750006124c2448096813721d43304087810e10ba04bcfd50d4e1c7c5f185b919ca03dc068849f073a03f40ba8d8e80ab000c2af80970082000c03a86a717c609a435888e70a020cb436381410876026c285849f00aa04fa04bc00300ea1a9c5f1855f1846142c429849f1f6e239c00b408f829e01e62bc817080ab049440740418006015424f4003808227c41e7844b000601d42228af9179a10fc020808f01e603b404b85f900f21e541f640798082111403c80f30896000c57c8190812f0a240a440798082028403c408f80060f3c22584450a09001e35e87fb04c2001a020c08f00070064001845113c5000e05b801900ea035435580df00061a642fd8aa2800702dc06a80df00ea1aac28580190006115c2398aa3177a0ecc5f9400380ea02dc06a80df0d5619e430a806d087e2a2c5c6863716a60d5c238850302362db48b483c307da034c076876d17e6000c1d780970576201c04b8463014201041f7835d063e0c841918ef881bf01d4355850b01be10fc2fd862681bf1af428580751226115c239887b114219ac34286831a1a2d4c06f8141154203840ab40df8d7a03d436540d588960f3a03cc55b00f1023e01f83ce80eb023c03a829c811f023c03a80d501be0f3c225803f079e0d5c00c89a10cee2f2206fc08f016d035604780b7011e00641e7844b00ea00fc0fe8b5307de0d5c07189e701be238c024822d175903064f08508811f3ed42af8353093e1aa4121405980b2023c75281611b5101d6060844500ea0f3a060c7cd084e0f3c036801d057101e60a780c102aa118c06a8d7b028e3d1c20f8fe9114627c4285815d0fea151407e807912fa09e453140d5829e055423185a9028605146bb850b02ba1fd42a287fb01aa35e4598839a82ab118c0a78d7f02aa3d4c1e0815d8bce17dc55b4155829e35fc0c5852708c6059c72240f185ee0f3a019c9370d7a00cc07840d781ae0352009c4790025053623e8012828f11fc009414588f6004a0a1c487002505062c285ce827b16140e8406f85c201ba09dc2cb00dd04de157806e826712d403741318b9a01ba096c5c900dd04960e3806e8227070403741058a3201ba080c51b00dd03e62d3806e81eb168c03740eb8a2601ba03fc6bb00dd01ae035807e815f09d4158405180620142025c23f0095022604481988017006400540ad80620c7204dc8790b9d024e2ab830280cb0f3c02889f3171a01944fb86790cda0a4c21084270cb219e44dc86490126271c6ac8c7f0a01024e0378b2b0821019603283890c92271c60b830901262fe2032c0f513e6108403288e30c9227dc08a80eb00de16944e385b9182e11dc04d801312ea118c20c80af015a1ef207ac0df138d03c64fb8421131e0e8c4c540eb884203ac4e340ad8f9602b2075c8d7137216e4009842914da08dc1e740e981da057204dc5b90e06026c28440e580da0f3a071c06d01e2324c0fe825e81c3142c2b0870a81bf0c7465a40db8c960a441b58454806727dc01989f2809f191c21e8372807b00f402740d987ee0f9c1b6850881af143403740d5855a01ba05dc0bb00dd022604483d119e5032e0138b2e818b25a403740bd8ac21b32057c0a10dc200bc12e8947015d02c633680a1036902960a8854904cd01c62d2806e809b20d4026406f814a02c400c806f00e20d4c038842f0f9a02f400981150ab226141ea8084817b272c038822f137500ce3298310803b18d400940118ab2004a006c011003a1904019844b001a04a414a40b180322652052c0191412273202dc1a90bfa17fc228849080430614010403d807a197c3288b4a809f2cec1cf8b3c807b0b7c5a1401380261f3421540138856004c0f5805b003226cc14e80d7007a118c11983d500260fd43c48fa1009e0edc55c8420809f10ac018885315bd00f6009886b0855004e00980191355004e01e80131352013c01e801308561b6405e84ab1349013e01e801308561e941ff8031134a15c4280403d81aa0edc30a804f0cda00f4062842b194a00641d684231322237c0528462807b185421580bd007a032c05883ff17fe1a643908500816302f403283fe807b0db431c803d15e602c448a850281ab035421540d780322602062c019136502f621583ff00620edc05e80d7069e00644c080c51365035e00c8930817b02f402d40cb8856032c1db80d580620ffa065c0190622260406589910d921b1436083ff141a24c41a782251365032e21583a90d8a23a421540bd941210aa05cc94b17161c42056cb8d0b2a0bfc21340898dbe0e24235405d8fc2032a018c019006202b435d80b90daa025402e80888063) (q (ReplayFast.packedGroup 6 0x3f8c009400d803e005c64684270046112c0fe800500a60f3408f800d00a200f200bc009000a014c0118017089600a41738237079a227c0ee8fe301fa047c34980248053313c00bc0230052005c08e844f0009005e00f8009000a008c0168003002d00b601180299736140200bc04302aa1402004c02b017a10fc08c8b6d000b001400b80230012149c0d84009951200160048017004600143d38db7192e1d3c02786a10d263f8c012ccc9003e008c22582f7187e191c0158fe30026109c37f850901ce137c254898910a200f2009c0a104ba00bc7628ec700262c9c6a2400580461404012801f0052005c2ad80050f6616dc00c898b126e27dc4d0812113e5009600f80290012005c011802d1736156c002843f004a24045d78af905ca19d47f1812d0472033421088f100b2118c09589b900ae24da012c50b190e009469740298052118c1d380170052118c01185610a02095411c819c80530564014802d80461402004c01f004607f40048ca90a01002680c8029025e04745cd843f003e008c80c81fd005a002428583e5014202c452d86ab193600da004c009006a007c5cd843f004640640168033014202bc54f4017803e005c02380490012406401f8081011e00d2024c017009204a407e84650056005c02480bd087e054c094856101fa142c02586270a8e017c4d6404b803e10840158017009202f421f812902e604ac2b0804701fa008c285804b127a04342a38549120202ec066804d1372015e47184a501163814680814d1bf9013600f8936809702f421f8c3c809303f4598910b0102018406783d3026a114415586a117064042023c01700461e9c6db82f71952020400688e6802f007c00b802b008e112c228804b071e0194023844b0056114400b804b071e01240b982d3003e114407e843f005a0acc01e84268093030c07e8b31010204d406380488097030c0ba834d0102031c00c80490cc5005e023844b0056114421f80fd08ca012c0408173002e00b413b82d280971a5c34e80c30a16031c10d821502a6026c024c0091245011e01580bd01022e6c01180470c8e2d4a023c0fd19ad00ae011850b0d9216c429485250056374c1b986930bfe17ec4ba8c4d07b100ae01580fd0a521b240298cdc8057149429486c900462bc43054023803e01ec2ae802300560064222875d18522e8c6a78641172a1b1c5bb85fd0bfe014c1a28427008e0864430803c808f03f408b403d8842262c49b89f7131e09f41d14023803e008c2b783ce8047008c2ae807b0b72007c00c802b088a349c614903b014e300436480f516ee108402e89b90092027c25280471be100ae00f83ce8047007c3ae83ce803f127c02586a90abe008c0158243009a00f400f404d89361c8a01ec50b0abe16bc5f68063205e1aa4015824300324094011804b0f4a00f42a781e52216020409a80cf018e0024416837b00fa03ec58c804d029100f62af80630a1616bc5f686a90056090c812802300963f8c35886bf007a002441686af009a0acc52582030ce501561098140807b157c031803d0b5e00ac2858bed205e006402587a504c6015410f893880ab204c47a825d08ea0154769403d8d522f8a015c6a900f1008e35485810c7601ec00c804b0d52157c3d2850b012a090c3e680dd0d7e1b1c02b82090916008c14f827905a2134c7e180ef010210bc01e80588047157c3d280190d52090c04a86c70412308c245850b17da012c03d86bf00ae03743e685b90c7600ac09a8bf118020f4c12e86a101fe016c26982bf136a3f0c3c2842f0046016412c80770962105c11480b280b70974168824518e62d54043404b893e012c1a98cbb045e1aa42af87a50a16090c012887107161a92025c04b06a608bc354855f0a16127c1ec824301f62532025c3530d52157c64a85fb02061b1435f809d093d00fe1f983cf007e0a0403a860d0d42016a01fc01900ea1af401f8a7f006900fe01f88a7079e02b417b86e0807f229c1e780ad0dc2228c4d083cf025e00fc22f8822807f0f3c05689f3137200fc044804b034202343d8858d084102361a7835b06aa0232047c0c7048206e4492408d8f923e5a044c075012d012e1a783c705c60b641e580be807f044c03a803f0d3e1a8434983fc807f0224025812d007d012e04486bd14fe03e43658075011a01bc43685e903e2318c04783c70096208c06481330151023e118900f02661f4c409408d811203e403a86a3020a0f1c22e885109720bbc807872b079e07c42668610811300d403ac01900c9012e54782a8807f044c07c813a80531b7c0148ab7011d00ce019825114c21b7c01f804b09ea13b405c82210195012e2d686df00ea012c014803311aa0f7c27d803f14c230441e782b90796094400c863301ce2e0463d8ab7084200643f18863084e00746d88b2080eb00fc0148c110066235481e85630a0900fe01988d5005209442d6803f003201b427984f909fe02e4044863322ce085c1a082d117ea0cdc22687e3027a12e406b403f8032298401f402994c20064014803f807e271a014ca6101ca298400c80b7006627dc01488d5079610844f980d1137100a65308019126e023405b80ab0066118c03a8049138e0b742b78ba500522be45e687150bc22a1c0408bad01262f12068c3470259032e17883ce816f006453080b68157006453080ab016f) (ReplayFast.packedGroup 5 0x26fa009c05100861b1c02e400f8d8e024455940058096000c013800f011201ac2fd86c70d7e0134015800500da006402b8501061e2b4480988e700b20052007c06d001e000c02b8013005628ac036855700320f5408a807500d1004e00c89ea801f0224002802b00da000c027802700ae004c01e85010d8a227c187801b00e6022c03e80650b36003a032c2d500ca3f8c102407d80fa0af47f181270409022e044804f007a1b140138003002601b402b861314c6069415b80c9029501ce044829300e60692025c003009502260018400810f0064042c0031389020634580a30fc6036203dc02d139101e602785510a9a0154075405d81860182017c05d005d004e1448012806308cc025400d801a0302002c031000901de006856480eb00341eb406d98460012035c8e50009019e00682f480cb00340914063801a128a030c00d123d017e51b800480bb00344f0405b801a2b2202cc00d1401015e2b6800480a715a400240518dae0012027c6a90009013635380048097003405a4049801a2372023c00d07c9010e006825c808300344cf403f801a268a01ec6b3000900ee04a8004807300343c24037801a06841e583e5022616ec2c58752806b006400a403382221772017c00d0dd500b600680b507aa260a00ac01511c100ae135800480530044221402786b2001200ac0191306005400b80258032223200bc35300090056200801f001a001405a8227002e0f54481810b0f1200ec7d08a770f9a193c221801500220212011c7cd0009007e0028401006200644e2401780322722009c87f00cd00365048004801700142b480388013087c0a0400781d61dc2002c019138e000e00f83cf0046001445187610a0200143b088a30046142c00181ab002614c2001c641004600143b080090ac2118c001800701d230e412540038016007c00485610a46190401181fd000a1d84451850b0a7e055c013810700062d8c00c8699196a10cc49b8357000e0bcc4c68301035e0282001c51d00060592005c0050ec2228c0118b528013114400287611146008c3a880f50012026400686ab001605041098b128017008c00288a30c82117c3a880f500161b0c285854f014a152a006c0050ea2008c3b088a30c82117c00480991fc600340cb842d0a99003601180051146190422f875101ea1d84004800b02a20032009c357023619dc629400d8c82117c5b6400b95162d8c7f18af10de6054c0a040098132118c07a864108be2d4c0038899019a0504035824b16620102002c023003e142c01580050012118c00b81fd00da003400980430016097401780031d99004e320845f00da07f429581ab054e))) (q (q (ReplayFast.packedGroup 4 0x10401f8db10621001e0018029022a05640048233008200fc00e807500ce12542808007061d002600189c5000600a408a85dd0f763e840048069007d00263c983108003008c00c8001000b000c03d40018006006408a8031000600d4002800117aa05640178019022a0c440168085002200244e486531011004601c8046800b0034000c019005a056402180050022000436380588023000c00c8115002200c4019400180020cac280400580a60012007c67b00a1001600c8bdf008600b4001801902b200ec36286bf000a00ac598800e8057000c027801902b2096401e88bd0016206c02283f0800b000c00c820700ee00140ef80c30096365417c802b062d012e01c82e300aa1eca021c003022a056409c80431c4e01261198229009100b600c808700ba019401181150096000c11981591266000c0c9878913063e8401683ab0ea6016a032c00313910176043804b0046000c08a802904661cec3e2835b032624ca003c1010c8e01c403f800712320424262813680b716dc02b4059800602042804039800600ec36380eb00ae044c098805b026e00e4394838501b612e202bc0eb00a600ec363804f04ae01ba01ac0030069014611980830e75013632f8420804316ec06240058042001201ec2c3000900ae1628004804f0b24002401b8006) (ReplayFast.packedGroup 2 0x3992004c00700761b1c011811500a60564000810f00122acc030836f007a002c00689f5007e08cc76f8ed1001e018c770400d82b2043c363806115660454006815b00ea3a3c02680631d49003676885890042011a004c00302b2272402485890b6e16ec02b400780461a2c08a8007001208cc0068ed28013)) (q (ReplayFast.packedGroup 1 0x564000810f0046014c01d802f002601e41b0848b004e017c00d40098006001c0ac8001021e008c01d81150d8e00240b4815f002a27245598061006e) (ReplayFast.packedGroup 0 0xc0008679003d000600b8003004a00640028009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42342 : (runProg 6 (evenMask 217) (s42342,get4 s42342 0) p42342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h103 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s42342 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3986 u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R Z5423 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,Z6220,Z1640,Z1640⟩,⟨(R u121 Z2547 121),(R Z7020 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4709 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z864,(R (R Z5545 u42 42) u50 50),Z864,Z864⟩,⟨Z1832,Z6480,Z1832,Z1832⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7248 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4979,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1082,(R (R Z5715 u42 42) u60 60),Z1082,Z1082⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6725,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z582,(R (R Z5315 u26 26) u91 91),Z582,Z582⟩,⟨(R u121 Z1271 121),Z5960,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2288,Z6848,Z2288,Z2288⟩,⟨Z3608,(R Z7821 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4266 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z754,(R (R Z5442 u91 91) u127 127),Z754,Z754⟩,⟨(R u65 Z1692 65),(R Z6288 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z7061,Z2655,Z2655⟩⟩,⟨⟨Z292,Z4818,Z292,Z292⟩,⟨Z915,(R Z5581 u117 117),Z915,Z915⟩,⟨Z1874,(R Z6560 u28 28),Z1874,Z1874⟩,⟨(R u121 Z2962 121),Z7277,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z477,(R (R Z5045 u50 50) u60 60),Z477,Z477⟩,⟨(R u7 Z1135 7),(R (R (R Z5788 u42 42) u60 60) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z6749,Z2171,Z2171⟩,⟨Z3412,(R (R Z7650 u28 28) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z599,(R (R Z5350 u26 26) u60 60),Z599,Z599⟩,⟨(R u84 Z1434 84),(R Z6024 u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2377 126),Z6870,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4406 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z788,(R (R Z5499 u91 91) u117 117),Z788,Z788⟩,⟨Z1749,(R Z6344 u116 116),Z1749,Z1749⟩,⟨(R u126 Z2809 126),(R Z7130 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4891 u50 50),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1002 84),(R Z5636 u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,Z6620,Z1924,Z1924⟩,⟨(R u126 Z3197 126),Z7425,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,(R (R Z5218 u91 91) u117 117),Z493,Z493⟩,⟨(R u71 Z1172 71),(R (R Z5856 u50 50) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2226 107),Z6780,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3469,(R Z7740 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z635,(R (R Z5377 u26 26) u42 42),Z635,Z635⟩,⟨(R Z1495 u94 94),Z6076,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2417,(R Z6915 u116 116),Z2417,Z2417⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4566 u42 42) u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z809,(R Z5517 u117 117),Z809,Z809⟩,⟨(R Z1787 u43 43),(R Z6412 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2837,Z7191,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4942 u26 26) u42 42),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1038,(R (R Z5670 u42 42) u60 60),Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z6696 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3315 u127 127),Z7485,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z551,(R (R Z5275 u42 42) u60 60),Z551,Z551⟩,⟨(R u84 Z1209 84),(R u58 Z5874 58),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2272 107),Z6811,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3524,Z7781,Z3524,Z3524⟩⟩,⟨⟨Z680,(R (R Z5405 u26 26) u50 50),Z680,Z680⟩,⟨Z1582,Z6136,Z1582,Z1582⟩,⟨(R u104 Z2485 104),Z6978,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4010 u42 42),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z723 7),(R (R Z5427 u91 91) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1651,Z6236,Z1651,Z1651⟩,⟨Z2605,(R Z7036 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z259,(R Z4750 u127 127),Z259,Z259⟩,⟨(R u84 Z894 84),Z5561,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1845 104),(R Z6496 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2914 104),(R (R Z7255 u28 28) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4989 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1105,(R (R Z5762 u42 42) u50 50),Z1105,Z1105⟩,⟨(R u104 (R Z2081 u103 103) 104),Z6732,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨Z3359,Z7608,Z3359,Z3359⟩⟩,⟨⟨Z586,(R (R (R Z5323 u26 26) u91 91) u117 117),Z586,Z586⟩,⟨Z1317,Z5976,Z1317,Z1317⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z6854 u116 116),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3614,(R Z7830 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4313 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z771,(R (R (R Z5467 u42 42) u50 50) u91 91),Z771,Z771⟩,⟨(R u65 Z1700 65),Z6304,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),Z7074,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z4830,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z940 u20 20),(R Z5585 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,Z6572,Z1885,Z1885⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7292 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z481,(R Z5050 u127 127),Z481,Z481⟩,⟨(R u7 Z1143 7),Z5829,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,(R Z6754 u28 28),Z2180,Z2180⟩,⟨Z3424,(R Z7696 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z609,(R (R Z5357 u26 26) u50 50),Z609,Z609⟩,⟨(R u84 Z1438 84),Z6036,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2386 126),Z6880,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4453 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z795,(R (R (R Z5504 u60 60) u91 91) u117 117),Z795,Z795⟩,⟨Z1754,Z6360,Z1754,Z1754⟩,⟨(R u126 Z2816 126),Z7145,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4896 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1010 84),(R Z5643 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1953 104),Z6632,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3207 126),(R Z7449 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z516 u43 43),Z5223,(R Z516 u43 43),(R Z516 u43 43)⟩,⟨Z1182,(R (R Z5860 u50 50) u60 60),Z1182,Z1182⟩,⟨(R u107 Z2235 107),Z6785,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3488,(R Z7751 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5381 u26 26) u42 42) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1499,(R Z6096 u116 116),Z1499,Z1499⟩,⟨(R u107 Z2428 107),Z6925,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4633 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z817 1),Z5524,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),Z6428,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2851,Z7199,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z365 71),(R Z4958 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1049,(R (R Z5696 u50 50) u60 60),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z6708,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3320,Z7508,Z3320,Z3320⟩⟩,⟨⟨Z559,Z5293,Z559,Z559⟩,⟨(R u84 Z1219 84),(R u58 Z5894 58),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2276 107),Z6820,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3545,(R Z7794 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z691,(R (R Z5410 u26 26) u60 60),Z691,Z691⟩,⟨(R Z1603 u127 127),Z6168,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2490,Z6988,Z2490,Z2490⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4030,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z739 71),(R Z5432 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1655 u94 94),Z6252,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2611 u122 122),(R Z7043 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z270,(R Z4794 u26 26),Z270,Z270⟩,⟨(R u84 Z902 84),(R Z5571 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1853,Z6512,Z1853,Z1853⟩,⟨(R u121 Z2954 121),Z7264,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z5000 u60 60),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1121,(R (R (R Z5775 u42 42) u50 50) u117 117),Z1121,Z1121⟩,⟨(R u121 Z2119 121),(R Z6738 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,(R Z7616 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z590,(R Z5340 u26 26),Z590,Z590⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5992 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2334,Z6860,Z2334,Z2334⟩,⟨Z3618,(R Z7849 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4346 u50 50) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z776,(R Z5483 u91 91),Z776,Z776⟩,⟨Z1706,(R u58 Z6313 58),Z1706,Z1706⟩,⟨(R Z2664 u116 116),(R Z7080 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4847 u60 60),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z944 84),(R Z5606 u60 60),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1895,Z6588,Z1895,Z1895⟩,⟨(R (R Z3118 u116 116) u122 122),Z7300,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z485,(R Z5196 u26 26),Z485,Z485⟩,⟨(R u7 Z1149 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u122 122),Z6760,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3434,(R Z7716 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z621,(R (R Z5361 u26 26) u60 60),Z621,Z621⟩,⟨Z1447,Z6048,Z1447,Z1447⟩,⟨(R u126 Z2393 126),Z6892,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4474 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z800,(R (R (R Z5508 u60 60) u91 91) u127 127),Z800,Z800⟩,⟨Z1758,Z6376,Z1758,Z1758⟩,⟨Z2826,Z7155,Z2826,Z2826⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4923,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5647 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1961 104),(R Z6648 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7457,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R Z5234 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1198,(R (R Z5864 u60 60) u117 117),Z1198,Z1198⟩,⟨(R u107 Z2239 107),(R Z6791 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3501,(R (R Z7757 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5397 u26 26) u50 50),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1557,Z6108,Z1557,Z1557⟩,⟨Z2454,Z6939,Z2454,Z2454⟩,Z3823⟩⟩,⟨⟨⟨Z163,(R Z4666 u60 60),Z163,Z163⟩,⟨(R u65 Z845 65),Z5529,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u103 103),Z6448,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2874 u103 103) u117 117),Z7204,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4965 u91 91) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1070 u69 69),(R Z5701 u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z2069 104),Z6714,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3324,(R Z7520 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z573,(R Z5305 u60 60),Z573,Z573⟩,⟨Z1223,(R u58 Z5910 58),Z1223,Z1223⟩,⟨Z2280,Z6835,Z2280,Z2280⟩,⟨Z3550,Z7800,Z3550,Z3550⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5414 u26 26) u117 117) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1614,Z6184,Z1614,Z1614⟩,⟨(R u104 Z2497 104),(R Z6995 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z746 71),(R (R Z5437 u50 50) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z6268,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,(R Z7051 u116 116),Z2620,Z2620⟩⟩,⟨⟨Z288,(R Z4800 u91 91),Z288,Z288⟩,⟨(R u84 Z906 84),(R Z5577 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1862 104),Z6532,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2958 121),Z7271,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z470,(R Z5035 u127 127),Z470,Z470⟩,⟨(R Z1127 u94 94),(R Z5780 u42 42),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),Z6742,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R Z7633 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z595,(R (R Z5346 u26 26) u50 50),Z595,Z595⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6008,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2344,Z6865,Z2344,Z2344⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4369,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z782,(R (R Z5492 u60 60) u91 91),Z782,Z782⟩,⟨Z1741,Z6324,Z1741,Z1741⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),(R Z7116 u116 116),(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4883 u50 50),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z997 84),(R Z5628 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6600,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7375 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z489,(R Z5208 u91 91),Z489,Z489⟩,⟨(R u71 Z1165 71),(R (R Z5852 u60 60) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2222 107),Z6764,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3445,(R Z7735 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z628,(R (R Z5371 u26 26) u60 60),Z628,Z628⟩,⟨Z1484,(R u58 (R Z6061 u28 28) 58),Z1484,Z1484⟩,⟨Z2403,Z6905,Z2403,Z2403⟩,Z3756⟩⟩,⟨⟨⟨Z88,(R Z4498 u117 117),Z88,Z88⟩,⟨Z805,Z5513,Z805,Z805⟩,⟨Z1762,Z6400,Z1762,Z1762⟩,⟨Z2830,(R Z7168 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z337 7),Z4934,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1023,(R Z5651 u127 127),Z1023,Z1023⟩,⟨(R u104 Z1966 104),(R Z6668 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z3303 126),(R Z7466 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z546,(R Z5245 u60 60),Z546,Z546⟩,⟨(R Z1205 u20 20),(R (R Z5868 u60 60) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2260,Z6799,Z2260,Z2260⟩,⟨Z3517,Z7772,Z3517,Z3517⟩⟩,⟨⟨Z657,(R (R Z5401 u26 26) u60 60),Z657,Z657⟩,⟨Z1574,Z6124,Z1574,Z1574⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6958,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3827⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4699,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z853 65),Z5537,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z6460,Z1822,Z1822⟩,⟨Z2878,(R Z7225 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),Z4971,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5705 u60 60),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z2073 104),Z6719,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3335,Z7569,Z3335,Z3335⟩⟩,⟨⟨Z577,(R (R Z5309 u117 117) u127 127),Z577,Z577⟩,⟨(R u84 Z1227 84),(R u58 Z5930 58),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2284,(R Z6842 u28 28),Z2284,Z2284⟩,⟨Z3591,(R Z7813 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),(R Z5418 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6200,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2503,Z7009,Z2503,Z2503⟩,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3990 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R Z5424 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1641,Z6224,Z1641,Z1641⟩,⟨(R u121 Z2548 121),Z7021,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4741 u42 42),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5547 u42 42) u117 117),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1833,Z6484,Z1833,Z1833⟩,⟨(R u104 Z2907 104),(R Z7249 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z422 65),Z4983,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1088,(R (R Z5741 u50 50) u60 60),Z1088,Z1088⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6727,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z3353,Z7601,Z3353,Z3353⟩⟩,⟨⟨Z583,(R (R (R Z5317 u26 26) u42 42) u91 91),Z583,Z583⟩,⟨(R u121 Z1279 121),Z5964,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2294,Z6849,Z2294,Z2294⟩,⟨Z3609,Z7822,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4274 u26 26) u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,(R (R Z5452 u60 60) u91 91),Z758,Z758⟩,⟨(R u65 Z1694 65),Z6292,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z7071,Z2657,Z2657⟩⟩,⟨⟨Z293,(R Z4822 u117 117),Z293,Z293⟩,⟨Z917,(R (R Z5582 u60 60) u117 117),Z917,Z917⟩,⟨Z1876,(R (R Z6564 u28 28) u116 116),Z1876,Z1876⟩,⟨(R u121 Z2963 121),(R Z7288 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z478,(R Z5047 u117 117),Z478,Z478⟩,⟨(R u7 Z1137 7),(R Z5819 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z6750,Z2173,Z2173⟩,⟨Z3413,(R Z7651 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z603,(R (R Z5351 u26 26) u127 127),Z603,Z603⟩,⟨(R u84 Z1435 84),Z6028,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2380 126),(R Z6872 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4407 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z790,(R Z5500 u91 91),Z790,Z790⟩,⟨Z1750,Z6348,Z1750,Z1750⟩,⟨(R u126 Z2812 126),(R Z7133 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4892 u50 50) u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1004 84),(R Z5637 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,(R (R u58 Z6621 58) u116 116),Z1931,Z1931⟩,⟨(R u126 Z3198 126),(R Z7444 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z496,(R (R Z5220 u60 60) u91 91),Z496,Z496⟩,⟨(R u71 Z1174 71),(R (R Z5857 u50 50) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2232 107),Z6782,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3470,(R Z7741 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z637,(R (R (R Z5378 u26 26) u42 42) u117 117),Z637,Z637⟩,⟨(R Z1496 u94 94),Z6080,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2423 u43 43),(R Z6922 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4570 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z810,Z5518,Z810,Z810⟩,⟨Z1788,Z6416,Z1788,Z1788⟩,⟨Z2839,(R Z7192 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4950 u26 26) u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1044,(R Z5683 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R u58 Z6697 58),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,Z7487,Z3317,Z3317⟩⟩,⟨⟨Z553,Z5287,Z553,Z553⟩,⟨Z1212,(R u58 Z5878 58),Z1212,Z1212⟩,⟨(R u107 Z2273 107),Z6814,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3527,Z7783,Z3527,Z3527⟩⟩,⟨⟨Z683,(R (R (R Z5406 u26 26) u50 50) u60 60),Z683,Z683⟩,⟨(R Z1600 u91 91),Z6144,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2487,(R Z6980 u116 116),Z2487,Z2487⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4018,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z725 7),(R (R Z5429 u60 60) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1652,Z6240,Z1652,Z1652⟩,⟨(R (R Z2607 u116 116) u122 122),Z7038,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z267,(R Z4782 u60 60),Z267,Z267⟩,⟨Z897,(R Z5562 u117 117),Z897,Z897⟩,⟨Z1848,Z6500,Z1848,Z1848⟩,⟨(R u104 Z2920 104),(R Z7256 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4990 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1108,(R (R Z5766 u42 42) u60 60),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6733,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3372,(R Z7610 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z587,(R (R (R Z5325 u26 26) u60 60) u91 91),Z587,Z587⟩,⟨Z1322,Z5980,Z1322,Z1322⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z6855,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3615,(R Z7832 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4319 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z772,(R (R Z5468 u42 42) u91 91),Z772,Z772⟩,⟨(R u65 Z1701 65),Z6308,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),Z7075,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4832 u50 50),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z941 u20 20),(R (R Z5586 u60 60) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1888,Z6576,Z1888,Z1888⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7297 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z482,(R (R Z5052 u60 60) u117 117),Z482,Z482⟩,⟨(R u7 Z1145 7),(R Z5831 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u122 122),Z6755,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3425,Z7701,Z3425,Z3425⟩⟩,⟨⟨Z615,(R Z5358 u26 26),Z615,Z615⟩,⟨Z1439,Z6040,Z1439,Z1439⟩,⟨(R u126 Z2388 126),(R Z6881 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4457,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z797,(R (R (R Z5505 u91 91) u117 117) u127 127),Z797,Z797⟩,⟨Z1755,(R Z6364 u28 28),Z1755,Z1755⟩,⟨(R u126 Z2818 126),(R Z7150 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4899 u60 60) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1013 84),Z5644,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1954 104),Z6640,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7450 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z517 u43 43),Z5227,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1184,(R (R Z5861 u50 50) u127 127),Z1184,Z1184⟩,⟨(R u107 Z2236 107),Z6786,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3491,(R (R Z7752 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5391 u26 26) u50 50),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1553,(R u58 Z6097 58),Z1553,Z1553⟩,⟨(R u107 Z2434 107),(R Z6936 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3803⟩⟩,⟨⟨⟨Z141,(R Z4634 u117 117),Z141,Z141⟩,⟨(R u1 Z823 1),Z5525,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1793 107),Z6436,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2858,(R Z7200 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),(R Z4961 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1051,(R Z5698 u117 117),Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R (R u58 Z6709 58) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,(R Z7510 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z561,(R (R Z5301 u50 50) u60 60),Z561,Z561⟩,⟨(R u84 Z1220 84),(R u58 Z5898 58),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2277 107),Z6822,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3546,(R Z7796 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z693,(R (R Z5411 u26 26) u127 127),Z693,Z693⟩,⟨(R (R Z1604 u91 91) u127 127),Z6172,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u104 Z2491 104),(R Z6990 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4042 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z740 71),(R (R Z5433 u42 42) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1656 u94 94),(R Z6256 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7044,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z271,(R (R Z4795 u26 26) u117 117),Z271,Z271⟩,⟨(R u84 Z903 84),(R (R Z5573 u50 50) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1855 104),Z6520,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2955 121),Z7265,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z5001 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1123 u94 94),(R (R Z5776 u42 42) u50 50),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6739,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3378,Z7622,Z3378,Z3378⟩⟩,⟨⟨Z591,(R (R Z5342 u26 26) u42 42),Z591,Z591⟩,⟨(R (R Z1339 u94 94) u122 122),Z5996,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2336,(R Z6861 u116 116),Z2336,Z2336⟩,⟨Z3619,(R Z7851 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4354 u91 91) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,(R (R Z5484 u91 91) u117 117),Z777,Z777⟩,⟨(R Z1734 u42 42),Z6316,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,Z7100,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4862 u42 42) u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z947 84),(R (R Z5611 u42 42) u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,Z6592,Z1897,Z1897⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7353 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z486,(R (R Z5198 u26 26) u42 42),Z486,Z486⟩,⟨(R u71 Z1158 71),(R Z5836 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u122 122),Z6761,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3439,(R Z7728 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z623,(R (R Z5362 u26 26) u127 127),Z623,Z623⟩,⟨Z1461,Z6052,Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6894,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4486,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z801,Z5509,Z801,Z801⟩,⟨Z1759,Z6380,Z1759,Z1759⟩,⟨Z2827,(R Z7156 u116 116),Z2827,Z2827⟩⟩,⟨⟨Z334,Z4925,Z334,Z334⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5648 u60 60) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1962 104),Z6652,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z7459 u116 116),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z5235,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1202,(R (R Z5865 u117 117) u127 127),Z1202,Z1202⟩,⟨(R u107 Z2240 107),Z6792,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3503,(R (R Z7764 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z652,(R Z5398 u26 26),Z652,Z652⟩,⟨Z1558,Z6112,Z1558,Z1558⟩,⟨Z2461,Z6950,Z2461,Z2461⟩,Z3824⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4682 u50 50),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z847 65),(R Z5530 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z6452,Z1818,Z1818⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z7211,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4966,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5702 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 Z2070 104),Z6715,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3325,(R (R Z7529 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z574,(R Z5306 u127 127),Z574,Z574⟩,⟨Z1224,(R u58 (R Z5914 u28 28) 58),Z1224,Z1224⟩,⟨Z2281,(R Z6839 u28 28),Z2281,Z2281⟩,⟨Z3572,(R Z7801 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5415 u26 26) u60 60),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6188,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2498 104),(R Z6997 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4114 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R Z5438 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z6272,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z7058 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z289,(R (R Z4811 u60 60) u91 91),Z289,Z289⟩,⟨Z908,Z5578,Z908,Z908⟩,⟨(R Z1868 u116 116),(R Z6536 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2959 121),Z7274,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z472,(R Z5036 u50 50),Z472,Z472⟩,⟨(R Z1128 u94 94),(R (R Z5781 u42 42) u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),Z6744,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z7639,Z3386,Z3386⟩⟩,⟨⟨Z596,(R Z5347 u26 26),Z596,Z596⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6016,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2345,Z6866,Z2345,Z2345⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4371,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z783,(R (R Z5493 u91 91) u127 127),Z783,Z783⟩,⟨Z1743,Z6328,Z1743,Z1743⟩,⟨Z2735,Z7121,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),(R Z4887 u60 60),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z998 84),Z5629,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6604,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7379,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z490,(R Z5209 u91 91),Z490,Z490⟩,⟨(R u71 Z1167 71),(R (R Z5853 u50 50) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2223 107),(R Z6769 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3446,(R Z7737 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z629,(R (R Z5374 u26 26) u42 42),Z629,Z629⟩,⟨Z1485,(R Z6064 u28 28),Z1485,Z1485⟩,⟨Z2404,Z6906,Z2404,Z2404⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4502,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z806,Z5514,Z806,Z806⟩,⟨Z1764,Z6404,Z1764,Z1764⟩,⟨Z2831,(R Z7170 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z339 7),(R Z4935 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1025,(R (R Z5652 u60 60) u127 127),Z1025,Z1025⟩,⟨Z1968,(R u58 Z6669 58),Z1968,Z1968⟩,⟨(R u126 Z3304 126),Z7470,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z547,(R Z5246 u127 127),Z547,Z547⟩,⟨Z1206,(R (R Z5869 u60 60) u117 117),Z1206,Z1206⟩,⟨(R u107 Z2269 107),Z6802,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3519,(R Z7774 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z663,(R (R Z5402 u26 26) u127 127),Z663,Z663⟩,⟨Z1577,Z6128,Z1577,Z1577⟩,⟨(R (R Z2479 u40 40) u64 64),Z6964,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3829⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4702 u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z854 65),(R Z5538 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,Z6464,Z1826,Z1826⟩,⟨Z2885,Z7227,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z398 1),(R Z4975 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1076,(R Z5706 u127 127),Z1076,Z1076⟩,⟨(R u104 Z2074 104),Z6720,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z578,(R Z5310 u60 60),Z578,Z578⟩,⟨Z1232,(R u58 Z5942 58),Z1232,Z1232⟩,⟨Z2285,(R Z6844 u28 28),Z2285,Z2285⟩,⟨Z3593,(R Z7815 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z710 7),(R Z5419 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,Z6204,Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z7014 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3998,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),(R (R Z5425 u50 50) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R Z6228 u116 116),Z1649,Z1649⟩,⟨(R Z2556 u117 117),Z7023,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4745 u50 50),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5549 u42 42) u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,(R Z6488 u116 116),Z1834,Z1834⟩,⟨(R u104 Z2912 104),(R Z7250 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4985 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5744,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z6729 u116 116),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨Z3355,Z7604,Z3355,Z3355⟩⟩,⟨⟨Z584,(R (R Z5319 u26 26) u91 91),Z584,Z584⟩,⟨(R u121 Z1280 121),Z5968,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6852,Z2295,Z2295⟩,⟨Z3610,Z7827,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4294 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z762,(R (R Z5453 u91 91) u127 127),Z762,Z762⟩,⟨(R u65 Z1695 65),Z6296,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R Z7072 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z294 u69 69),(R Z4824 u60 60),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z928,(R (R Z5583 u117 117) u127 127),Z928,Z928⟩,⟨Z1879,(R u58 (R Z6565 u28 28) 58),Z1879,Z1879⟩,⟨(R (R u121 Z2964 121) u122 122),Z7289,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z479,Z5048,Z479,Z479⟩,⟨(R u7 Z1139 7),(R (R Z5826 u50 50) u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2175,Z6751,Z2175,Z2175⟩,⟨Z3415,Z7659,Z3415,Z3415⟩⟩,⟨⟨Z605,(R (R Z5353 u26 26) u42 42),Z605,Z605⟩,⟨Z1436,(R u58 Z6029 58),Z1436,Z1436⟩,⟨(R u126 Z2382 126),Z6878,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4422,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z791,(R (R Z5501 u60 60) u91 91),Z791,Z791⟩,⟨Z1752,Z6352,Z1752,Z1752⟩,⟨(R u126 Z2813 126),(R (R Z7135 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4893 u50 50) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1007 84),(R (R Z5641 u50 50) u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1951 104),(R Z6624 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3201 126),(R Z7445 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z514,(R (R Z5221 u91 91) u127 127),Z514,Z514⟩,⟨(R u71 Z1175 71),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2233 107),(R Z6783 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3471,(R (R Z7746 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z641,(R (R Z5379 u26 26) u42 42),Z641,Z641⟩,⟨(R Z1497 u94 94),(R u58 Z6085 58),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2425,Z6923,Z2425,Z2425⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4582 u42 42) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z811,(R Z5519 u60 60),Z811,Z811⟩,⟨(R Z1789 u43 43),Z6420,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2848,Z7193,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z363 71),(R Z4952 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1046,(R Z5685 u60 60),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6700,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,(R Z7488 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z555,(R Z5288 u117 117),Z555,Z555⟩,⟨(R u84 Z1213 84),(R u58 Z5886 58),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2274 107),(R Z6816 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3531,(R Z7792 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z687,(R (R (R Z5407 u26 26) u50 50) u127 127),Z687,Z687⟩,⟨(R (R Z1601 u91 91) u127 127),Z6148,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u104 Z2488 104),Z6983,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4022,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z733 71),(R (R Z5430 u91 91) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1653 u94 94),Z6244,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7040,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z268,(R (R Z4789 u26 26) u42 42),Z268,Z268⟩,⟨Z899,Z5563,Z899,Z899⟩,⟨(R u104 Z1849 104),Z6504,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u104 Z2924 104),Z7258,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z436,Z4994,Z436,Z436⟩,⟨Z1114,(R (R Z5768 u42 42) u50 50),Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z6735,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,Z7612,Z3373,Z3373⟩⟩,⟨⟨Z588,(R Z5332 u26 26),Z588,Z588⟩,⟨Z1328,Z5984,Z1328,Z1328⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z6856,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3616,(R Z7838 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4322 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z774,(R (R (R Z5471 u42 42) u60 60) u91 91),Z774,Z774⟩,⟨(R u65 Z1703 65),(R u58 (R Z6309 u28 28) 58),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),Z7078,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4836 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z942 u20 20),(R Z5596 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,Z6580,Z1893,Z1893⟩,⟨Z3107,Z7298,Z3107,Z3107⟩⟩,⟨⟨Z483,(R Z5054 u60 60),Z483,Z483⟩,⟨(R u7 Z1146 7),(R Z5832 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u122 122),Z6756,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3427,(R Z7710 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z618,(R (R Z5359 u26 26) u117 117),Z618,Z618⟩,⟨(R u84 Z1440 84),(R u58 Z6041 58),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2390 126),(R Z6883 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4462 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z798,(R (R Z5506 u60 60) u91 91),Z798,Z798⟩,⟨Z1756,Z6368,Z1756,Z1756⟩,⟨(R Z2821 u117 117),Z7152,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4901 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1017 84),(R Z5645 u60 60),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,Z6644,Z1957,Z1957⟩,⟨Z3231,(R (R Z7451 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z518 u43 43),Z5230,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1196,(R (R (R Z5862 u50 50) u60 60) u127 127),Z1196,Z1196⟩,⟨(R u107 Z2237 107),Z6789,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3498,(R Z7753 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5395 u26 26) u60 60),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1554,Z6100,Z1554,Z1554⟩,⟨(R u107 Z2440 107),Z6937,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3806⟩⟩,⟨⟨⟨Z159,(R Z4646 u127 127),Z159,Z159⟩,⟨(R u65 Z840 65),Z5527,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1799 107),Z6440,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7201,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4962 u91 91) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1054,Z5699,Z1054,Z1054⟩,⟨(R u104 Z2067 104),(R Z6712 u116 116),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3322,Z7513,Z3322,Z3322⟩⟩,⟨⟨Z564,(R Z5303 u117 117),Z564,Z564⟩,⟨(R u84 Z1221 84),(R u58 Z5902 58),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2278 107),Z6831,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3547,Z7797,Z3547,Z3547⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5412 u26 26) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6176,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2493,(R Z6992 u28 28),Z2493,Z2493⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4046 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),(R Z5435 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1658 u94 94),Z6260,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2613,Z7046,Z2613,Z2613⟩⟩,⟨⟨Z272,(R (R Z4797 u26 26) u60 60),Z272,Z272⟩,⟨(R u84 Z904 84),(R (R Z5575 u50 50) u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1857 104),Z6524,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2956 121),Z7269,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z467,Z5031,Z467,Z467⟩,⟨(R Z1124 u94 94),(R (R (R Z5777 u42 42) u50 50) u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6740,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3382,(R Z7628 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z593,(R Z5344 u26 26),Z593,Z593⟩,⟨(R (R Z1340 u94 94) u122 122),Z6000,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2339,Z6862,Z2339,Z2339⟩,⟨Z3620,(R Z7852 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4362 u60 60) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z779,(R (R Z5487 u91 91) u127 127),Z779,Z779⟩,⟨Z1739,Z6320,Z1739,Z1739⟩,⟨Z2672,(R Z7105 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4866 u42 42) u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z950 84),(R (R Z5615 u42 42) u60 60),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,(R Z6596 u116 116),Z1902,Z1902⟩,⟨(R Z3120 u122 122),(R Z7355 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z487,(R Z5201 u26 26),Z487,Z487⟩,⟨(R u71 Z1161 71),(R (R Z5841 u50 50) u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2220 107),(R Z6762 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3441,(R Z7732 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z625,(R (R Z5363 u26 26) u42 42),Z625,Z625⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6056,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2396,(R Z6899 u116 116),Z2396,Z2396⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4490 u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z803,Z5510,Z803,Z803⟩,⟨Z1760,Z6392,Z1760,Z1760⟩,⟨Z2828,Z7157,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z335 7),Z4929,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5649 u117 117) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1963 104),Z6660,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3301 126),Z7461,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u107 Z532 107),Z5239,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1203 u20 20),(R Z5866 u60 60),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2241 107),Z6794,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3505,(R (R Z7768 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z653,(R (R Z5399 u26 26) u117 117),Z653,Z653⟩,⟨Z1560,Z6116,Z1560,Z1560⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6955,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3825⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4686 u50 50) u60 60),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u65 Z849 65),(R Z5531 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z6456 u28 28),Z1820,Z1820⟩,⟨(R (R Z2876 u103 103) u127 127),Z7218,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z387,Z4967,Z387,Z387⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5703 u60 60) u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 Z2071 104),Z6716,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3326,(R Z7530 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z575,(R Z5307 u117 117),Z575,Z575⟩,⟨(R u84 Z1225 84),(R u58 Z5918 58),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2282,(R Z6840 u28 28),Z2282,Z2282⟩,⟨Z3575,Z7802,Z3575,Z3575⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5416 u26 26) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6192,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2499,(R (R Z6999 u28 28) u116 116),Z2499,Z2499⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4197,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),(R (R Z5439 u91 91) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z6280,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7059,Z2632,Z2632⟩⟩,⟨⟨Z290,(R (R Z4812 u91 91) u127 127),Z290,Z290⟩,⟨Z909,(R Z5579 u60 60),Z909,Z909⟩,⟨Z1871,(R Z6544 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z7275,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z473,(R Z5040 u60 60),Z473,Z473⟩,⟨Z1129,(R (R (R Z5784 u42 42) u60 60) u117 117),Z1129,Z1129⟩,⟨Z2164,Z6745,Z2164,Z2164⟩,⟨Z3388,(R Z7641 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z597,(R (R Z5348 u26 26) u117 117),Z597,Z597⟩,⟨(R u84 Z1431 84),Z6020,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2346,(R Z6867 u116 116),Z2346,Z2346⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4390,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z785,(R (R (R Z5497 u50 50) u60 60) u91 91),Z785,Z785⟩,⟨Z1744,Z6336,Z1744,Z1744⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z7126 u116 116),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4888 u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z999 84),(R Z5631 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6608,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7381 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z491,(R Z5214 u91 91),Z491,Z491⟩,⟨(R u71 Z1169 71),(R Z5854 u50 50),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2224 107),Z6772,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3447,(R Z7738 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z631,(R (R Z5375 u26 26) u42 42),Z631,Z631⟩,⟨Z1487,Z6068,Z1487,Z1487⟩,⟨Z2411,(R Z6907 u28 28),Z2411,Z2411⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4506 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z807,(R Z5515 u50 50),Z807,Z807⟩,⟨Z1765,Z6408,Z1765,Z1765⟩,⟨Z2833,(R Z7172 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z340 7),(R Z4939 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1027,(R Z5661 u60 60),Z1027,Z1027⟩,⟨Z1969,Z6672,Z1969,Z1969⟩,⟨(R u126 Z3305 126),(R Z7472 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z548,(R Z5266 u60 60),Z548,Z548⟩,⟨(R Z1207 u20 20),(R (R (R Z5871 u60 60) u117 117) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2270 107),(R Z6808 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3521,Z7778,Z3521,Z3521⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5403 u26 26) u50 50),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1578,(R Z6132 u28 28),Z1578,Z1578⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6972 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3830⟩⟩,⟨⟨⟨Z189,(R Z4706 u127 127),Z189,Z189⟩,⟨(R u65 Z856 65),(R Z5541 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z6468,Z1827,Z1827⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7229,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4977 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1077,(R (R Z5707 u60 60) u127 127),Z1077,Z1077⟩,⟨(R u104 Z2075 104),(R Z6721 u28 28),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3341,(R Z7593 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z579,(R Z5311 u127 127),Z579,Z579⟩,⟨(R u121 Z1268 121),(R u58 Z5950 58),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2286,(R Z6845 u28 28),Z2286,Z2286⟩,⟨Z3594,(R Z7817 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z713 7),(R Z5420 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,Z6208,Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z7016,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3967 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4002,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),(R Z5426 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,Z6232,Z1650,Z1650⟩,⟨Z2596,(R Z7032 u116 116),Z2596,Z2596⟩⟩,⟨⟨Z247,(R Z4749 u60 60),Z247,Z247⟩,⟨(R u84 Z892 84),(R (R Z5550 u42 42) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1838,Z6492,Z1838,Z1838⟩,⟨Z2913,(R Z7253 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z427 65),(R Z4987 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1103,(R (R Z5752 u60 60) u127 127),Z1103,Z1103⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6731,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z3357,Z7605,Z3357,Z3357⟩⟩,⟨⟨Z585,(R (R Z5320 u26 26) u91 91),Z585,Z585⟩,⟨(R Z1282 u91 91),Z5972,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2310,Z6853,Z2310,Z2310⟩,⟨Z3613,(R Z7828 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4306 u26 26) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z770,(R (R Z5463 u91 91) u127 127),Z770,Z770⟩,⟨(R u65 Z1698 65),Z6300,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z7073,Z2659,Z2659⟩⟩,⟨⟨(R Z295 u69 69),(R Z4825 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z938 u20 20),(R Z5584 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1883,(R Z6568 u28 28),Z1883,Z1883⟩,⟨(R u121 Z3046 121),(R Z7290 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z480,(R Z5049 u60 60),Z480,Z480⟩,⟨(R u7 Z1141 7),(R Z5828 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6753,Z2177,Z2177⟩,⟨Z3422,(R Z7688 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z606,(R Z5356 u26 26),Z606,Z606⟩,⟨(R u84 Z1437 84),Z6032,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2384 126),(R Z6879 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4450,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z794,(R (R Z5502 u91 91) u127 127),Z794,Z794⟩,⟨Z1753,Z6356,Z1753,Z1753⟩,⟨(R u126 Z2815 126),Z7141,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4895,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1008 84),(R (R Z5642 u50 50) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1952 104),Z6628,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z3202 126),(R Z7446 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z515 u43 43),Z5222,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1177,(R (R (R Z5859 u50 50) u117 117) u127 127),Z1177,Z1177⟩,⟨(R u107 Z2234 107),Z6784,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3472,(R Z7750 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z644,(R (R (R Z5380 u26 26) u42 42) u60 60),Z644,Z644⟩,⟨(R Z1498 u94 94),Z6092,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2427 u43 43),Z6924,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4630,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z814 1),(R Z5520 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),Z6424,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2850,Z7198,Z2850,Z2850⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4953 u91 91),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1047,(R Z5686 u127 127),Z1047,Z1047⟩,⟨(R u7 Z1995 7),(R Z6704 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,(R Z7502 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z557,(R Z5290 u60 60),Z557,Z557⟩,⟨(R u84 Z1215 84),(R u58 Z5890 58),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2275 107),Z6818,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3534,Z7793,Z3534,Z3534⟩⟩,⟨⟨Z689,(R (R Z5408 u26 26) u117 117),Z689,Z689⟩,⟨(R (R Z1602 u91 91) u127 127),Z6160,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u104 Z2489 104),Z6985,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4026 u50 50),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z736 71),(R Z5431 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1654 u94 94),Z6248,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7042,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z269,(R (R Z4793 u26 26) u50 50),Z269,Z269⟩,⟨(R u84 Z901 84),(R Z5565 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1851 104),Z6508,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2926 u116 116),Z7261,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z440,Z4995,Z440,Z440⟩,⟨Z1118,(R (R Z5772 u42 42) u60 60),Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z6737,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,Z7614,Z3375,Z3375⟩⟩,⟨⟨Z589,(R (R Z5338 u26 26) u60 60),Z589,Z589⟩,⟨(R (R Z1336 u94 94) u122 122),Z5988,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2325,Z6859,Z2325,Z2325⟩,⟨Z3617,(R Z7842 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4330 u42 42) u91 91),Z35,Z35⟩,⟨Z775,(R (R (R Z5472 u42 42) u91 91) u127 127),Z775,Z775⟩,⟨(R u65 Z1704 65),(R Z6312 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),Z7079,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4837 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z943,(R Z5597 u127 127),Z943,Z943⟩,⟨Z1894,(R u58 Z6585 58),Z1894,Z1894⟩,⟨Z3116,Z7299,Z3116,Z3116⟩⟩,⟨⟨Z484,(R (R Z5056 u60 60) u127 127),Z484,Z484⟩,⟨(R u7 Z1148 7),(R (R Z5833 u60 60) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u122 122),Z6757,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3428,Z7714,Z3428,Z3428⟩⟩,⟨⟨Z620,(R Z5360 u26 26),Z620,Z620⟩,⟨(R Z1443 u91 91),Z6044,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u126 Z2391 126),(R Z6891 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4467 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z799,(R (R Z5507 u91 91) u127 127),Z799,Z799⟩,⟨Z1757,Z6372,Z1757,Z1757⟩,⟨Z2825,Z7154,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4903 u60 60) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5646 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1960,(R (R u58 Z6645 58) u116 116),Z1960,Z1960⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7452 u28 28),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z5231 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1197,(R Z5863 u117 117),Z1197,Z1197⟩,⟨(R u107 Z2238 107),Z6790,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3500,(R Z7755 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5396 u26 26) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1555,Z6104,Z1555,Z1555⟩,⟨(R (R Z2451 u103 103) u127 127),Z6938,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3821⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4654,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z843 65),(R Z5528 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),(R Z6444 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7203,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4964 u60 60) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1060,(R Z5700 u60 60),Z1060,Z1060⟩,⟨(R u104 Z2068 104),Z6713,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3323,Z7518,Z3323,Z3323⟩⟩,⟨⟨(R Z572 u28 28),Z5304,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1222,(R u58 Z5906 58),Z1222,Z1222⟩,⟨Z2279,Z6832,Z2279,Z2279⟩,⟨Z3548,Z7799,Z3548,Z3548⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5413 u26 26) u60 60) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1606,Z6180,Z1606,Z1606⟩,⟨(R u104 Z2495 104),(R Z6994 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4069,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z745 71),(R Z5436 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z6264,Z1659,Z1659⟩,⟨Z2619,Z7049,Z2619,Z2619⟩⟩,⟨⟨Z287,(R Z4799 u91 91),Z287,Z287⟩,⟨(R u84 Z905 84),(R (R Z5576 u50 50) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1859,(R Z6528 u116 116),Z1859,Z1859⟩,⟨(R u121 Z2957 121),(R Z7270 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z469,(R Z5032 u117 117),Z469,Z469⟩,⟨(R Z1126 u94 94),(R (R (R Z5778 u42 42) u50 50) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6741,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3384,(R Z7632 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z594,(R Z5345 u26 26),Z594,Z594⟩,⟨Z1358,Z6004,Z1358,Z1358⟩,⟨Z2342,Z6863,Z2342,Z2342⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4367 u91 91) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z780,(R (R Z5490 u91 91) u117 117),Z780,Z780⟩,⟨Z1740,(R u58 Z6321 58),Z1740,Z1740⟩,⟨(R (R (R Z2688 u20 20) u50 50) u60 60),Z7109,(R (R (R Z2688 u20 20) u50 50) u60 60),(R (R (R Z2688 u20 20) u50 50) u60 60)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4882 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z969 u91 91),(R (R Z5616 u42 42) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1919 u69 69) u103 103),(R u58 Z6597 58),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7370,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z488,(R (R Z5206 u26 26) u60 60),Z488,Z488⟩,⟨(R u71 Z1163 71),(R (R Z5848 u60 60) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2221 107),Z6763,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3443,(R Z7734 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z626,(R (R Z5367 u26 26) u50 50),Z626,Z626⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6060,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2401,Z6903,Z2401,Z2401⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4494,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z804,(R Z5511 u42 42),Z804,Z804⟩,⟨Z1761,(R Z6396 u116 116),Z1761,Z1761⟩,⟨Z2829,(R Z7161 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z336 7),Z4932,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5650 u60 60),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1965 104),Z6664,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3302 126),Z7465,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z5241 u50 50),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1204 u20 20),(R Z5867 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,⟨Z3506,Z7769,Z3506,Z3506⟩⟩,⟨⟨Z654,(R Z5400 u26 26),Z654,Z654⟩,⟨Z1566,Z6120,Z1566,Z1566⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6957 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3826⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4690 u50 50) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u65 Z851 65),Z5534,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R u58 Z6457 58),Z1821,Z1821⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z7220,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4968,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5704 u117 117) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 Z2072 104),Z6717,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3328,Z7549,Z3328,Z3328⟩⟩,⟨⟨Z576,(R (R Z5308 u60 60) u117 117),Z576,Z576⟩,⟨(R u84 Z1226 84),(R u58 Z5926 58),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2283,(R Z6841 u28 28),Z2283,Z2283⟩,⟨Z3589,Z7812,Z3589,Z3589⟩⟩,⟨⟨Z705,(R (R (R Z5417 u26 26) u60 60) u127 127),Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6196 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u104 Z2500 104),Z7006,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4221,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),(R (R Z5441 u60 60) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z6284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z7060,Z2652,Z2652⟩⟩,⟨⟨Z291,Z4813,Z291,Z291⟩,⟨Z910,(R Z5580 u127 127),Z910,Z910⟩,⟨Z1873,(R Z6548 u28 28),Z1873,Z1873⟩,⟨(R u121 Z2961 121),(R Z7276 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,(R Z5041 u127 127),Z476,Z476⟩,⟨(R u7 Z1132 7),(R (R Z5786 u42 42) u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,(R Z6746 u116 116),Z2166,Z2166⟩,⟨Z3390,(R Z7648 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z598,(R Z5349 u26 26),Z598,Z598⟩,⟨Z1432,(R (R u58 Z6021 58) u116 116),Z1432,Z1432⟩,⟨Z2347,Z6868,Z2347,Z2347⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4405 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z787,(R (R (R Z5498 u50 50) u91 91) u127 127),Z787,Z787⟩,⟨Z1746,Z6340,Z1746,Z1746⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z7128 u28 28),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4890 u50 50) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1001 84),(R Z5632 u50 50),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6616,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3195 126),Z7419,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z492,(R (R Z5216 u50 50) u91 91),Z492,Z492⟩,⟨(R u71 Z1171 71),(R (R Z5855 u50 50) u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2225 107),(R Z6777 u116 116),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3455,(R (R Z7739 u28 28) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z632,(R (R (R Z5376 u26 26) u42 42) u50 50),Z632,Z632⟩,⟨Z1490,Z6072,Z1490,Z1490⟩,⟨Z2415,Z6910,Z2415,Z2415⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z808,Z5516,Z808,Z808⟩,⟨Z1771,(R u58 (R Z6409 u28 28) 58),Z1771,Z1771⟩,⟨Z2836,Z7189,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R Z4940 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1032,(R (R Z5666 u42 42) u50 50),Z1032,Z1032⟩,⟨Z1975,Z6692,Z1975,Z1975⟩,⟨(R u126 Z3306 126),(R Z7484 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z550,(R (R Z5271 u42 42) u50 50),Z550,Z550⟩,⟨(R Z1208 u20 20),(R (R Z5872 u60 60) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u107 Z2271 107),Z6810,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3522,(R Z7780 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z679,(R (R (R Z5404 u26 26) u50 50) u117 117),Z679,Z679⟩,⟨Z1581,(R u58 Z6133 58),Z1581,Z1581⟩,⟨(R u104 Z2482 104),Z6973,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z859,(R Z5543 u42 42),Z859,Z859⟩,⟨Z1828,Z6472,Z1828,Z1828⟩,⟨(R (R Z2900 u54 54) u64 64),Z7244,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4978 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1079,(R (R Z5711 u42 42) u50 50),Z1079,Z1079⟩,⟨(R u104 Z2076 104),Z6724,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3351,(R (R Z7595 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z580,(R (R Z5312 u60 60) u127 127),Z580,Z580⟩,⟨(R u121 Z1270 121),Z5956,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2287,(R (R Z6846 u28 28) u116 116),Z2287,Z2287⟩,⟨Z3596,Z7819,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5421 u42 42) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1639,Z6212,Z1639,Z1639⟩,⟨(R u121 Z2542 121),Z7018,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42342 ok42342)
