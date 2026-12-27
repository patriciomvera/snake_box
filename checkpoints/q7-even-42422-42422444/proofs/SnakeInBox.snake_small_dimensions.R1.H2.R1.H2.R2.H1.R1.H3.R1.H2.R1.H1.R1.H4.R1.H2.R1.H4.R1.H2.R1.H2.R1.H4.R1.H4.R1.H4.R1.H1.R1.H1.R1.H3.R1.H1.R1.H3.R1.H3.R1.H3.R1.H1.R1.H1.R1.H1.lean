import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227993) (lf 57349) (lf 57349)) (node (lf 87045020344130017658339344) (lf 1080958476085690412) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691372719) (lf 1080992560946430036) (lf 106115691372719) (lf 106115691372719)) (node (lf 8634112179769926238370) (lf 7305703369191469744150) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9740205143287027277830) (lf 589831) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589991) (lf 102266795671606) (lf 12416589991) (lf 12416589991)) (node (lf 1026932878448541828) (lf 5682263782215928414216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856897071) (lf 828759099465662500) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088337) (lf 1144016568389681176) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 1144016568389894202) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 7674737322161552801800) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 936853188446388286) (lf 17114800375) (lf 17114800375))) (node (node (lf 48930482233365) (lf 837755297430192156) (lf 48930482233365) (lf 48930482233365)) (node (lf 828761849185206420) (lf 14630469704) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108007568621060294) (lf 882806691430170636) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3162391))) (node (node (node (lf 1204357) (lf 9059893259) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 9150611975841031946284) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588483047582) (lf 9371972930014716657754) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 531485236082262054) (lf 7010483408616565243930) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 81000834017453136398098442) (lf 1117012563684425818) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 1080963973643829302) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 6493947543058389352456) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203907735783) (lf 7453250308979743342630) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5570207763) (lf 981896874993221656) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446959) (lf 1026926274868215872) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297862) (lf 7305577262904345001996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905708208312) (lf 972891881070067792) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 6862900449933387776138) (lf 8412634117704157593628) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015642742935) (lf 1144039658134208584) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 828747003763834900) (lf 1794139) (lf 1794139)) (lf 3326241))) (node (node (node (lf 2483101701) (lf 810733704162213916) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 9150449850652492824628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115221553312) (lf 136355548954736) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870067985174806694) (lf 882806692369694746) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 1035913683047514136) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 139650191573046) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206375243971) (lf 828753600028393480) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372022478413690945710) (lf 8781532975879558823974) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46731190542357) (lf 15301640216) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 8634058116775067467840) (lf 106114751766673) (lf 106114751766673)) (node (lf 131955422757008) (lf 8781325796003048243212) (lf 131955422757008) (lf 131955422757008)) (node (lf 3187075) (lf 8781623061066245931070) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 136349911810076) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 1080976068271833164) (lf 16711622837) (lf 16711622837)) (node (lf 1794205) (lf 7674611227969055965204) (lf 1794205) (lf 1794205)) (lf 3211569))) (node (node (node (lf 13221666949) (lf 864791193341919286) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1144013269855010868) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9150666053121420951658) (lf 1613893) (lf 1613893)) (node (lf 60480320782378) (lf 1071957877122252832) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1302663) (lf 1116991671687872536) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 918836583665827898) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 882806691161735176) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 7969930282029413957674) (lf 679987) (lf 679987))) (node (node (lf 30238650343447) (lf 94568469331996) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 981896874993221704) (lf 12148170899) (lf 12148170899)) (node (lf 14967054547) (lf 7969714092754625363980) (lf 14967054547) (lf 14967054547)) (lf 3244301)) (node (node (lf 6375596055) (lf 9371765739143089799212) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 1117012562409111636) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 6493947550754970746902) (lf 1859683) (lf 1859683)) (lf 3227975)))) (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 112161729380396) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117023) (lf 1144046255204073556) (lf 140200686117023) (lf 140200686117023)) (node (lf 55531914428452) (lf 8781442895090918227990) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 221195) (lf 125353654517832) (lf 221195) (lf 221195)) (node (lf 1368201) (lf 864791188845625398) (lf 1368201) (lf 1368201)) (node (lf 1630279) (lf 7969660047360073564168) (lf 1630279) (lf 1630279)) (node (lf 61030076833839) (lf 882806693040783396) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456909) (lf 1144019866924613656) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 8781559980984648679432) (lf 7449731143) (lf 7449731143)) (node (lf 2089207) (lf 909834889216999492) (lf 2089207) (lf 2089207))) (node (node (lf 50031738724379) (lf 8043645193033766928412) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 1080983764853276744) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568620961942) (lf 972878683977744396) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3293463))) (node (node (node (lf 1204359) (lf 85771235328024) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 9150666019036560490540) (lf 15235063971) (lf 15235063971)) (node (lf 4362584112) (lf 126459138850916) (lf 4362584112) (lf 4362584112)) (node (lf 16577847527) (lf 6493992588950267789338) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 15704612970) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831894059) (lf 112162400469046) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166964745) (lf 7674539163777948139528) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485287) (lf 855785095410728998) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013707411) (lf 119852807913496) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 1116998268757803072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843418129) (lf 8191020978444014092300) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826908110910) (lf 1071975470918910040) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 8043618172539877081226) (lf 1035913683047972892) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925142) (lf 1144040757645852744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51683154083914) (lf 6272613642368306118676) (lf 51683154083914) (lf 51683154083914)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 12080185396) (lf 15369281699) (lf 15369281699)) (node (lf 5570601027) (lf 8855473108646722584676) (lf 5570601027) (lf 5570601027)) (node (lf 16712081639) (lf 7674593220167616217120) (lf 16712081639) (lf 16712081639))) (node (node (lf 385055) (lf 1144000075715018776) (lf 385055) (lf 385055)) (node (lf 8633859947400709554314) (lf 9371972910223507357750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8043708269824413548682) (lf 8781397851398063046664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584202800) (lf 828759099868315690) (lf 7584202800) (lf 7584202800))) (node (node (lf 83417800140907063963435012) (lf 16643981336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174817457) (lf 126456722931776) (lf 16174817457) (lf 16174817457)) (node (lf 6107586579) (lf 828747003226963980) (lf 6107586579) (lf 6107586579)) (node (lf 3260675) (lf 8781623064364780814404) (lf 3260675) (lf 3260675))) (node (node (lf 10805813389) (lf 8855491083462813499420) (lf 10805813389) (lf 10805813389)) (node (lf 34638576050203) (lf 9150566957436944203852) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312102422429726) (lf 891813891221798932) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3326257))) (node (node (node (lf 188423) (lf 1116992772475125814) (lf 188423) (lf 188423)) (node (lf 10847144912192639614982) (lf 8634058110177997701172) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55530505183301) (lf 5534653800828964536328) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411765419) (lf 7969876233336327274528) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 100060390408216) (lf 1695903) (lf 1695903)) (node (lf 96768634470564) (lf 1026922976333332538) (lf 96768634470564) (lf 96768634470564)) (node (lf 112713566560397) (lf 972878683709308936) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 972878686393663536) (lf 2023603) (lf 2023603))) (node (node (lf 10256632915856673923078) (lf 8412526031313100505116) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12550824099) (lf 1053954470104891464) (lf 12550824099) (lf 12550824099)) (node (lf 16577716441) (lf 6272640659568023879692) (lf 16577716441) (lf 16577716441)) (lf 3162383)) (node (node (lf 12819112095) (lf 9371783753541599313964) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 15704342612) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 828750302432985110) (lf 7181492323) (lf 7181492323)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3342687) (lf 286731) (lf 286731)) (node (lf 105563922088092) (lf 119858310889516) (lf 105563922088092) (lf 105563922088092)) (node (lf 140200551866543) (lf 128657491050586) (lf 140200551866543) (lf 140200551866543)) (node (lf 125909316706469) (lf 936849887629803542) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 1117004867103031372) (lf 1269899) (lf 1269899)) (node (lf 12416491657) (lf 8486367065097252634678) (lf 12416491657) (lf 12416491657)) (node (lf 12027736542807803314182) (lf 6493929528659879837704) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110620845065368920025317422) (lf 1071957877390688292) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940553) (lf 589848) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 9371972912422530613306) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 5903624713299868942348) (lf 14966989007) (lf 14966989007)) (node (lf 2023607) (lf 1071964475802632260) (lf 2023607) (lf 2023607))) (node (node (lf 85232590831888008332066826) (lf 981870486714122268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 531458844581576726) (lf 15435874376) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 48933972287513) (lf 7969849200743446724620) (lf 48933972287513) (lf 48933972287513)) (lf 3244315))) (node (node (node (lf 1597579) (lf 105557411430407) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 819754093865517108) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 139653278580836) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 828753601236353050) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 16644137080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 1116992771199762486) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852041) (lf 7674566185375712411656) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773485231) (lf 936849888703545382) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 128649974677528) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 9150503900445091135552) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716465226540187664) (lf 6124994649384040972300) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140204310388927) (lf 7969876249829001691198) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719541) (lf 1117024657037197384) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967070923) (lf 7305631310497920057364) (lf 14967070923) (lf 14967070923)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 94562832187399) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 1144013269854912564) (lf 15369347237) (lf 15369347237)) (node (lf 14161584323) (lf 9150639028225121796196) (lf 14161584323) (lf 14161584323)) (node (lf 1974501) (lf 7453277327278972731424) (lf 1974501) (lf 1974501))) (node (node (lf 1187979) (lf 11543085080) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 9150666024534118629430) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 7453250292487068925960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507191877809) (lf 936849888971980842) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339626117) (lf 1117018059967332376) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 9371972915721065496640) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7453178237092054122508) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 2214846491) (lf 7527082324569524437036) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 136353133035596) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357382577569822) (lf 999900282278887444) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3350935))) (node (node (node (lf 1237127) (lf 981890281211904064) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 125356405981236) (lf 12282290339) (lf 12282290339)) (node (lf 55531042021381) (lf 6272523563778688778248) (lf 55531042021381) (lf 55531042021381)) (node (lf 130857655943338) (lf 8191327234213792120864) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1140957193) (lf 1035927976698888216) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1116994970222919738) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 7305766411889671651336) (lf 14027432077) (lf 14027432077)) (node (lf 135255098540210) (lf 7674728336952530599984) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 819742003734659206) (lf 9371756723147742019612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557179428) (lf 119852807913544) (lf 3557179428) (lf 3557179428)) (node (lf 16577667223) (lf 828755799320117260) (lf 16577667223) (lf 16577667223)) (lf 3293455)) (node (node (lf 14966579355) (lf 9150449846254446313516) (lf 14966579355) (lf 14966579355)) (node (lf 96111964126363120197550110) (lf 1035953265466703956) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772459235) (lf 7453223278585886048278) (lf 15772459235) (lf 15772459235)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 128654404042796) (lf 1335331) (lf 1335331)) (node (lf 7084410014100092207262) (lf 8486529214475047567450) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808365607) (lf 7969885235038023893014) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 42334217805837) (lf 1138772) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515697) (lf 12214403126) (lf 1515697) (lf 1515697)) (node (lf 15503777987) (lf 5903651732698609958920) (lf 15503777987) (lf 15503777987)) (node (lf 132507192090855) (lf 8781532974780047196196) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7674638256168252833928) (lf 131948912115736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 918839882200711232) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 6493920523659648335884) (lf 16040714443) (lf 16040714443)) (node (lf 8121139288) (lf 1071965575314260038) (lf 8121139288) (lf 8121139288))) (node (node (lf 102814874558611) (lf 1053928081825792028) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091735) (lf 17046683720) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601361141784) (lf 8781587004781436207116) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3178785))) (node (node (node (lf 7158066364012550996100) (lf 1105944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 837768491569725492) (lf 29140078338083) (lf 29140078338083)) (node (lf 869299194036617376) (lf 139653412798566) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805726941383) (lf 8781415875692177211418) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 85766739034136) (lf 139275) (lf 139275)) (node (lf 102815948431523) (lf 9150566945342316298294) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 828752500516749320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762366017710) (lf 7231979452087373643814) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 14630469656) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 1144019866924777536) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912791199888) (lf 7305586270103599759372) (lf 114912791199888) (lf 114912791199888)) (node (lf 140204243271870) (lf 8781541996272953114686) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 17594132365324) (lf 8855419025868775440412) (lf 17594132365324) (lf 17594132365324)) (node (lf 136902151184567) (lf 13690896460) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 828752501322055700) (lf 122610245066907) (lf 122610245066907)) (lf 3260715))) (node (node (node (lf 10000375941) (lf 98960878764039) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 1026919677798547508) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235342531) (lf 8855491124144743727206) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 882806692772347936) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 12080021528) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 105565599039546) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 7674638242969750470664) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 7674701312056231444522) (lf 974931) (lf 974931))) (node (node (lf 98966046916740) (lf 1117024657037197336) (lf 98966046916740) (lf 98966046916740)) (node (lf 3959873587) (lf 9150639008433912496192) (lf 3959873587) (lf 3959873587)) (node (lf 48384216547396) (lf 828750301761896460) (lf 48384216547396) (lf 48384216547396)) (lf 3293449)) (node (node (lf 2080595991) (lf 6863008545114027376684) (lf 2080595991) (lf 2080595991)) (node (lf 104466155454634) (lf 9150639015030982262860) (lf 104466155454634) (lf 104466155454634)) (node (lf 140202699612319) (lf 7969930269934786052116) (lf 140202699612319) (lf 140202699612319)) (lf 3293509))) (node (node (node (lf 9739988966106397196292) (lf 112159514787912) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 139650057355316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 7969624018563054534664) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 828755800930730020) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731785) (lf 102259413696536) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 9150503897146556252218) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 7305793433487435923464) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 8781587024572645507120) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768329) (lf 8043600157037493141532) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973740181) (lf 128649974677576) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577716423) (lf 828759097855049740) (lf 16577716423) (lf 16577716423)) (lf 3227925)) (node (node (lf 1318945) (lf 981879282807144492) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 1053968763756265556) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 7674593214670058078230) (lf 15504007363) (lf 15504007363)) (lf 3293521))))) (node (node (node (node (node (lf 90117) (lf 3277145) (lf 90117) (lf 90117)) (node (lf 10625473221738958618640) (lf 1116987273641525292) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115691372703) (lf 1117021358502264916) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 7453277321781414592534) (lf 1876069) (lf 1876069))) (node (node (lf 9731907717) (lf 1105992) (lf 9731907717) (lf 9731907717)) (node (lf 1450151) (lf 8412553067204515938358) (lf 1450151) (lf 1450151)) (node (lf 125357547602052) (lf 5903624711100845686792) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826572574767) (lf 7010555471708161441828) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436219409) (lf 12885426200) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 7969885227341442498568) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 972881985465417790) (lf 2040055) (lf 2040055))) (node (node (lf 48929945329673) (lf 9150422815860589019164) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517749035156) (lf 1026940568519524424) (lf 99517749035156) (lf 99517749035156)) (node (lf 999917878626533526) (lf 891813890684928012) (lf 999917878626533526) (lf 999917878626533526)) (lf 3211543))) (node (node (node (lf 1335429) (lf 85771235328007) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 8634112148975479734316) (lf 11208532131) (lf 11208532131)) (node (lf 9371806279240076607646) (lf 8855491117547673960538) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16040911075) (lf 7231844337501482516506) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017453136196747268) (lf 15301640199) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 25841543503907) (lf 1116992771199664182) (lf 25841543503907) (lf 25841543503907)) (node (lf 40136939708425) (lf 828747002958528520) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058031) (lf 8781415882289246978086) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 13690830872) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 1035933474257174592) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 7453151215494289850380) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 999913478834339920) (lf 2089087) (lf 2089087))) (node (node (lf 8043492070650799079562) (lf 9150503880653881835548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505322647) (lf 1053968763756265544) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909905947) (lf 7010456383720266088468) (lf 52232909905947) (lf 52232909905947)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 85771235786780) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 918833285130944564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1597507) (lf 139654083887216) (lf 1597507) (lf 1597507)) (node (lf 16175128805) (lf 936849887898239002) (lf 16175128805) (lf 16175128805))) (node (node (lf 253963) (lf 1053928081825431576) (lf 253963) (lf 253963)) (node (lf 129205167055019) (lf 8486529194683838267446) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314784459) (lf 7231871349203642138632) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 8781541983078813581350) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 15435874328) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 8855419045659984740416) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 6051225687487578062860) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7674737355146901635140) (lf 3195139) (lf 3195139))) (node (node (lf 10537361557) (lf 139648446742556) (lf 10537361557) (lf 10537361557)) (node (lf 16711688377) (lf 1117004865827668044) (lf 16711688377) (lf 16711688377)) (node (lf 1679517) (lf 828759098391920660) (lf 1679517) (lf 1679517)) (lf 3244337))) (node (node (node (lf 13221798021) (lf 100064886947894) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 119858847760436) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505150531) (lf 9372063010803357253738) (lf 55530505150531) (lf 55530505150531)) (node (lf 58830449360938) (lf 7674701306558673305632) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1433735) (lf 1144013269854748696) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 102260219117626) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432139) (lf 891813890416492552) (lf 14027432139) (lf 14027432139)) (node (lf 64877763379250) (lf 882806693846089776) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 84022336846697872777953286) (lf 9150359765465805717532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 13690830920) (lf 12550856883) (lf 12550856883)) (node (lf 14564352199) (lf 828752500785184780) (lf 14564352199) (lf 14564352199)) (lf 3260685)) (node (node (lf 6375858207) (lf 7084387488397454164012) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 1144034160575987796) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 7453178242589612261398) (lf 6913040483) (lf 6913040483)) (lf 3260743)))) (node (node (node (node (lf 155655) (lf 3244383) (lf 155655) (lf 155655)) (node (lf 106113677893777) (lf 9150503889449974857772) (lf 106113677893777) (lf 106113677893777)) (node (lf 105015911309487) (lf 1144050653250650196) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778552356) (lf 855785094336987158) (lf 6778552356) (lf 6778552356))) (node (node (lf 352267) (lf 126453166161992) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 864791189650931766) (lf 12416589989) (lf 12416589989)) (node (lf 56630151028807) (lf 6051207670890045292552) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324303) (lf 891813892295540772) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026940557) (lf 112155286896664) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 7969930263337716285448) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 936856486981271620) (lf 17114783927) (lf 17114783927))) (node (node (lf 50031738740763) (lf 9150449837458353291292) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 1117012562409111624) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568218308758) (lf 1071957875780075532) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326231))) (node (node (node (lf 1597575) (lf 94567328481304) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 9372062976718496792620) (lf 11476983971) (lf 11476983971)) (node (lf 4362584096) (lf 128658162139236) (lf 4362584096) (lf 4362584096)) (node (lf 16040911047) (lf 7969732114849716273178) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 16643981319) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831861283) (lf 8412634131997808754742) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933703852101) (lf 828750301493461000) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994831) (lf 882806693175001126) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 688152) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 1144019866924679232) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396576851988690042896) (lf 8781316788803793485836) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826907979838) (lf 7305793463174249873470) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1286173) (lf 1080949679992766492) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 1080992560946430024) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51683154083866) (lf 828750302298767380) (lf 51683154083866) (lf 51683154083866)) (lf 3227943))) (node (node (node (lf 2483200005) (lf 1116978478823964700) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436579) (lf 1035926877187407924) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033746499) (lf 9150621013826612281444) (lf 5033746499) (lf 5033746499)) (node (lf 1974503) (lf 6494019613846566944800) (lf 1974503) (lf 1974503))) (node (node (lf 647199) (lf 94562832187416) (lf 647199) (lf 647199)) (node (lf 8633913991695816810634) (lf 9150620988537844842550) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634004080183119200394) (lf 6494019600652427411464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7583957040) (lf 7010555475006696325162) (lf 7583957040) (lf 7583957040))) (node (node (lf 83418980732527781374738436) (lf 17046683672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686353) (lf 136352327729216) (lf 16174686353) (lf 16174686353)) (node (lf 1794259) (lf 7010456379322219577356) (lf 1794259) (lf 1794259)) (node (lf 3293443) (lf 7969930297422576746566) (lf 3293443) (lf 3293443))) (node (node (lf 10537312397) (lf 9150638988642703196188) (lf 10537312397) (lf 10537312397)) (node (lf 34088820293674) (lf 125358016593996) (lf 34088820293674) (lf 34088820293674)) (node (lf 1576329145188302878) (lf 909828289731313684) (lf 1576329145188302878) (lf 1576329145188302878)) (lf 3244351))) (node (node (node (lf 319495) (lf 1144014370239397942) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 8855419039062914973748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55531042054213) (lf 5682227753418909384712) (lf 55531042054213) (lf 55531042054213)) (node (lf 129207851638955) (lf 7969885240535582031904) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 981884780365135896) (lf 1695919) (lf 1695919)) (node (lf 96768634470540) (lf 1035930175722291258) (lf 96768634470540) (lf 96768634470540)) (node (lf 13758980237) (lf 999900281473581064) (lf 13758980237) (lf 13758980237)) (node (lf 1859795) (lf 1071957878195994672) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 8486313007608072929308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 1080976068271767624) (lf 12550824083) (lf 12550824083)) (node (lf 14967054487) (lf 828753600296828940) (lf 14967054487) (lf 14967054487)) (lf 3211535)) (node (node (lf 14966595743) (lf 864785691287486508) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956087) (lf 16107044948) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181459523) (lf 7969714098252183502870) (lf 7181459523) (lf 7181459523)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3260783) (lf 548875) (lf 548875)) (node (lf 864779649745649808) (lf 8412697176895033917484) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200551866527) (lf 131956025983066) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369543845) (lf 972878684648833046) (lf 15369543845) (lf 15369543845))) (node (node (lf 1400971) (lf 688135) (lf 1400971) (lf 1400971)) (node (lf 1515685) (lf 9150449851752004452406) (lf 1515685) (lf 1515685)) (node (lf 12027736546106405347334) (lf 828744803935240200) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 110621361578709332567638062) (lf 7674701308757696561188) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879587985) (lf 125351037042712) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 9371981919621785370682) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 6051198665889813790732) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 936857586492899398) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957988797898440714) (lf 10469572636) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 101717107957927) (lf 15704342600) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 7969876222341210996748) (lf 66526426865689) (lf 66526426865689)) (lf 3277083))) (node (node (node (lf 1335443) (lf 5637341195) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 8043600170231632674868) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 128658296356966) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 6494019610548032061466) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046280383705464964) (lf 1117021359777448042) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 1144014369366638646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 396360752573235268) (lf 7969714090555602108424) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 140203773452495) (lf 972878685722574886) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013756563) (lf 131948912214040) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 12885590080) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 6272568601973985820684) (lf 132505178595533) (lf 132505178595533)) (node (lf 140204310257855) (lf 8781532989073698357310) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143888187405) (lf 8412697168098940895260) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 1144046255204073544) (lf 12416639157) (lf 12416639157)) (node (lf 14967070875) (lf 7969714097152671875092) (lf 14967070875) (lf 14967070875)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 94567328809004) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 112162266251316) (lf 12148056197) (lf 12148056197)) (node (lf 15235326147) (lf 9371999957110039068772) (lf 15235326147) (lf 15235326147)) (node (lf 2040037) (lf 7969786161343779700768) (lf 2040037) (lf 2040037))) (node (node (lf 1187975) (lf 1026915279751708696) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 9372062982216054931510) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 7674611221371986198536) (lf 1679437) (lf 1679437)) (node (lf 16174948529) (lf 972878685991010346) (lf 16174948529) (lf 16174948529))) (node (node (lf 810733704834072708) (lf 1144040757645852696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 8634112159970596012096) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 7969687071156861091852) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 2214846487) (lf 8043591158634331406380) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276699) (lf 139651667968076) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587355) (lf 1071957876316946452) (lf 17114587355) (lf 17114587355)) (lf 3178821))) (node (node (node (lf 1368199) (lf 1116998270033264704) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 128654940913716) (lf 12282355879) (lf 12282355879)) (node (lf 97926090784102505085681668) (lf 6493884492663606050824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207784521898) (lf 6272640672762163413028) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214731789) (lf 1116992771199516696) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1144016568389795898) (lf 3288719403) (lf 3288719403)) (node (lf 13758931085) (lf 7674701293364533772296) (lf 13758931085) (lf 13758931085)) (node (lf 2023543) (lf 7969876242132420296752) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 6863008536317934354460) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557179412) (lf 688200) (lf 3557179412) (lf 3557179412)) (node (lf 14967005383) (lf 7010528436916257636364) (lf 14967005383) (lf 14967005383)) (lf 3326223)) (node (node (lf 12819095703) (lf 9371810775139363586092) (lf 12819095703) (lf 12819095703)) (node (lf 96114251527134608856825886) (lf 1080989262411497556) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15369789635) (lf 7969732112650693017622) (lf 15369789635) (lf 15369789635)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 136350985551916) (lf 2617548835) (lf 2617548835)) (node (lf 9371810785588751548590) (lf 8634103167064992415834) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 65428391780423) (lf 7969930271034297679894) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 80999653353768227677749252) (lf 14630469639) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450121) (lf 1026920777310076982) (lf 1450121) (lf 1450121)) (node (lf 15503843527) (lf 6051225685288554807304) (lf 15503843527) (lf 15503843527)) (node (lf 140203907735787) (lf 7969930278730879074340) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 136347495497752) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 105558754000960) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972615) (lf 828743704692031500) (lf 14966972615) (lf 14966972615)) (node (lf 991320) (lf 936859785516154954) (lf 991320) (lf 991320))) (node (node (lf 120407060603027) (lf 1080949679992668188) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 1035953265466703944) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486395928) (lf 828744804740546580) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3211553))) (node (node (node (lf 1089541) (lf 1138712) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 8043618184630142189620) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115624272048) (lf 131957099724906) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805726941351) (lf 7453277323980437848090) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139271) (lf 85767544340504) (lf 139271) (lf 139271)) (node (lf 129204227498147) (lf 125356540198966) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 7969732104954111623176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 7969849215037097885734) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004465171) (lf 1026940568519524376) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 119859653066816) (lf 12953460909) (lf 12953460909)) (node (lf 1080978823360118928) (lf 7453160222693544607756) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140204243140798) (lf 7969930293024530235454) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88521223397525) (lf 9150566931048665137180) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622839) (lf 1026932871938080844) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 828753600833699860) (lf 122610245001371) (lf 122610245001371)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 918833289358835764) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 1035926877187506228) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 9150639029324633423974) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 891813892027105312) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 1026919677798285336) (lf 1302667) (lf 1302667)) (node (lf 26391299309604) (lf 8412580091001303466042) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535388872717) (lf 7969786148149640167432) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 8781505956480817807402) (lf 974899) (lf 974899))) (node (node (lf 810733704834072708) (lf 1144050653250650136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282405043) (lf 9150666030031676768320) (lf 12282405043) (lf 12282405043)) (node (lf 48384216547348) (lf 7010483400919983849484) (lf 48384216547348) (lf 48384216547348)) (lf 3326217)) (node (node (lf 4228112411) (lf 7084369473998944649260) (lf 4228112411) (lf 4228112411)) (node (lf 104466155454618) (lf 9150666036628746534988) (lf 104466155454618) (lf 104466155454618)) (node (lf 17114587343) (lf 8781623037976501747732) (lf 17114587343) (lf 17114587343)) (lf 3342661))) (node (node (node (lf 79791760533807327459983364) (lf 5637734407) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 9150639001836842729524) (lf 11879637157) (lf 11879637157)) (node (lf 125907840311429) (lf 8190984947447971807240) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574827) (lf 7010528450110397169700) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473609) (lf 12482723864) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 12482936890) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 7674728314962298044424) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 8191327243009885143088) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233367) (lf 9150404801462079504412) (lf 48930482233367) (lf 48930482233367)) (node (lf 99517816152213) (lf 131948912214088) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966907031) (lf 7010555458514021908492) (lf 14966907031) (lf 14966907031)) (lf 3277077)) (node (node (lf 35736342749213) (lf 11543314476) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691405487) (lf 1080990361923141716) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 6494019608349008805910) (lf 15504007331) (lf 15504007331)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 155653) (lf 155653)) (node (lf 10625612834976808796176) (lf 1144008871808401452) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200686117047) (lf 1144042956669141076) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778798148) (lf 7674638250666331865110) (lf 6778798148) (lf 6778798148))) (node (node (lf 79174032212100) (lf 589835) (lf 79174032212100) (lf 79174032212100)) (node (lf 12416508041) (lf 8486340043499488362550) (lf 12416508041) (lf 12416508041)) (node (lf 1026932878448541828) (lf 6272559592575707807752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438324327) (lf 7969786163542802956324) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940489) (lf 1035933474257109016) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 8781541966586139164680) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 1071961177267748926) (lf 16712130743) (lf 16712130743))) (node (node (lf 48930482233353) (lf 9371783744745506291740) (lf 48930482233353) (lf 48930482233353)) (node (lf 101167217803412) (lf 1035947767908483144) (lf 101167217803412) (lf 101167217803412)) (node (lf 1108007568621060246) (lf 909828289194442764) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3227927))) (node (node (node (lf 1597573) (lf 9060286475) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 9150620983040286703660) (lf 11476967587) (lf 11476967587)) (node (lf 1581121) (lf 9150666044325327929434) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 7305631313796454940698) (lf 15504007367) (lf 15504007367))) (node (node (lf 95118293082253) (lf 15301927012) (lf 95118293082253) (lf 95118293082253)) (node (lf 58826892337187) (lf 1144014369366540342) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933703852103) (lf 7231817306008113594376) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203907735759) (lf 828759099599880230) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 1026932871938015256) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 1053947873035092032) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523156041) (lf 7674512144379207122956) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438225983) (lf 1071971072872398928) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8043618172539944263818) (lf 10469670940) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7010591510958326464662) (lf 1080990361923141704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 7231817312605183361044) (lf 52232909840411) (lf 52232909840411)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 981870490002604060) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 98961684234292) (lf 11611185315) (lf 11611185315)) (node (lf 4765294659) (lf 139654620758136) (lf 4765294659) (lf 4765294659)) (node (lf 16711999717) (lf 7969732118148251156512) (lf 16711999717) (lf 16711999717))) (node (node (lf 385035) (lf 1080949679992307736) (lf 385035) (lf 385035)) (node (lf 129205167022243) (lf 8855464076158700388406) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 7674593206973476683784) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856716849) (lf 8781559997477323096102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 15704342552) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 9150566950839874437184) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 6272586616372495335436) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 7969885260326791331908) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 8855464061865049227292) (lf 88521223348365) (lf 88521223348365)) (node (lf 1116998273120780468) (lf 119860458373196) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14631403676) (lf 855785094202769428) (lf 14631403676) (lf 14631403676)) (lf 3260721))) (node (node (node (lf 7231862348606289805445) (lf 12214951990) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 8412697181293080428596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042021443) (lf 9372063014101892137072) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411962059) (lf 7969849211738563002400) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695879) (lf 837769590141796376) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 981886979388538938) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 909828288926007304) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 891813893100847152) (lf 2023651) (lf 2023651))) (node (node (lf 10256524826167014998022) (lf 810733699665920028) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12282388643) (lf 1026932871938015304) (lf 12282388643) (lf 12282388643)) (node (lf 14564352151) (lf 7010501415318493364236) (lf 14564352151) (lf 14564352151)) (lf 3293453)) (node (node (lf 10805829787) (lf 837764093523214380) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244527) (lf 15301640276) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181475939) (lf 7674539171474529533974) (lf 7181475939) (lf 7181475939)) (lf 3293511)))) (node (node (node (node (lf 548871) (lf 3277151) (lf 548871) (lf 548871)) (node (lf 864779649745649808) (lf 11543412780) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 105015911309471) (lf 125358956118106) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789637) (lf 882806692101259286) (lf 15369789637) (lf 15369789637))) (node (node (lf 614411) (lf 136348770959432) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 105565330604086) (lf 11879620745) (lf 11879620745)) (node (lf 12027628456416746422278) (lf 6124994647185017716744) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438291535) (lf 936849888569327652) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 5637734424) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 8855464078357723643962) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 5534689831825006821388) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 972885284000301124) (lf 2023655) (lf 2023655))) (node (node (lf 50031738707987) (lf 9371810766343270563868) (lf 50031738707987) (lf 50031738707987)) (node (lf 65425170161703) (lf 1144034160575987784) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 7231979437793722482700) (lf 1777753) (lf 1777753)) (lf 3162395))) (node (node (node (lf 1204363) (lf 98965375057944) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 819754093060210740) (lf 12013854883) (lf 12013854883)) (node (lf 35738289045536) (lf 131956697071716) (lf 35738289045536) (lf 35738289045536)) (node (lf 16040911015) (lf 6272640667264605274138) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 16644104312) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 9150503894947532996662) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 7231844327605877866504) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411994799) (lf 891813892429758502) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 125351037141016) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 918839882737614912) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901283135817486237712) (lf 5682272791614206427148) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826371108926) (lf 7453367415764194721854) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 18143888236565) (lf 1116978477548601372) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 1117021358502264904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51683154018330) (lf 7010483405318030360596) (lf 51683154018330) (lf 51683154018330)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 810742500255236140) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 1080962874132201524) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 9371981942711529554020) (lf 13356277955) (lf 13356277955)) (node (lf 2040039) (lf 7969759139746015428640) (lf 2040039) (lf 2040039))) (node (node (lf 647215) (lf 94563637493784) (lf 647215) (lf 647215)) (node (lf 8633913990596238000266) (lf 9371981917422762115126) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478226456714) (lf 828755799051681800) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194321) (lf 7674638261661448142890) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980840614172431630340) (lf 1035953265466703896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132504104607889) (lf 139650862661696) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 7231817308207136849932) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 7969930299621600002122) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 9150666010240467468316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34088820293658) (lf 128656551526476) (lf 34088820293658) (lf 34088820293658)) (node (lf 12913288357382577569822) (lf 936849887495585812) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3277119))) (node (node (node (lf 581639) (lf 12483387450) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 9150566944242804670516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 5903588682303826657288) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857656139978) (lf 7969903254934091546656) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7600842271574581133446) (lf 12214255640) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119165653132) (lf 1053944574500208698) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027432133) (lf 1071957875511640072) (lf 14027432133) (lf 14027432133)) (node (lf 1859763) (lf 7231979457584931782704) (lf 1859763) (lf 1859763))) (node (node (lf 12282159251) (lf 8855247889082935050268) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 1117004865827602504) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577667271) (lf 7453232280287582666764) (lf 16577667271) (lf 16577667271)) (lf 3244303)) (node (node (lf 10671579287) (lf 8043645201829859950636) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956063) (lf 16643981396) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181459491) (lf 6272631657866327261206) (lf 7181459491) (lf 7181459491)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 105563922088080) (lf 9150566939844758159404) (lf 105563922088080) (lf 105563922088080)) (node (lf 140200551833775) (lf 136354072559706) (lf 140200551833775) (lf 140200551833775)) (node (lf 125909249589412) (lf 7969849206241004863510) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1663115) (lf 1106004) (lf 1663115) (lf 1663115)) (node (lf 1351817) (lf 918834384642572342) (lf 1351817) (lf 1351817)) (node (lf 12027736546106338197510) (lf 7453160220494521352200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361578709332299202606) (lf 7969849213937586257956) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14027071633) (lf 126450682888216) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 9150666026733141884986) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 6124985642184786214924) (lf 13893198023) (lf 13893198023)) (node (lf 8121139288) (lf 972886383511928902) (lf 8121139288) (lf 8121139288))) (node (node (lf 85232590957989897410068490) (lf 1026906483658915868) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957911) (lf 16107044936) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426767385) (lf 8781541968785162420236) (lf 66526426767385) (lf 66526426767385)) (lf 3293467))) (node (node (node (lf 1597587) (lf 9328820248) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 100067638165556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691323553) (lf 131956831289446) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 7453250302382673575962) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980976582794) (lf 819740897712504856) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 999900283486847014) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 136347495596056) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 1080969471202066496) (lf 12953460911) (lf 12953460911)) (node (lf 132505178579089) (lf 6493929530858903093260) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773386943) (lf 7674737351848366751806) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 17594132414484) (lf 8486484144393913319452) (lf 17594132414484) (lf 17594132414484)) (node (lf 136901614297269) (lf 1144050653250650184) (lf 136901614297269) (lf 136901614297269)) (node (lf 14698504347) (lf 6272631656766815633428) (lf 14698504347) (lf 14698504347)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 1116987274916986924) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 9150503893848021368884) (lf 15369412773) (lf 15369412773)) (node (lf 13624729795) (lf 9372026978707803340900) (lf 13624729795) (lf 13624729795)) (node (lf 2040049) (lf 8781442900588476366880) (lf 2040049) (lf 2040049))) (node (node (lf 1302673) (lf 1116987273641295896) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 864793387868880954) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 828759097586614280) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 7231979454286396899370) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85771907383428) (lf 1080992560946429976) (lf 85771907383428) (lf 85771907383428)) (node (lf 3959857203) (lf 9150620994035402981440) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 8781343810401557757964) (lf 46734814781461) (lf 46734814781461)) (lf 3227913)) (node (node (lf 4228128799) (lf 98967589650476) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 8486529206778466173004) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070879) (lf 7969849205141493235732) (lf 14967070879) (lf 14967070879)) (lf 3195205))) (node (node (node (lf 1630343) (lf 1144019866924613643) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 131953475846196) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 828739306377019400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071985919098699946) (lf 828753601907441700) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473613) (lf 1144014369366392856) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 918836584202731578) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 7969849198544423469064) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523817079) (lf 7969903263730184568880) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 7084369465202851627036) (lf 13745439023113) (lf 13745439023113)) (node (lf 29140413874196) (lf 125351037141064) (lf 29140413874196) (lf 29140413874196)) (node (lf 14967005335) (lf 7674611223571009454092) (lf 14967005335) (lf 14967005335)) (lf 3178773)) (node (node (lf 14966579351) (lf 918828887084433452) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608588390430) (lf 1117018059967332436) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789603) (lf 6494001593950499291158) (lf 15369789603) (lf 15369789603)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 139649520484396) (lf 2885984291) (lf 2885984291)) (node (lf 9371810785588751548574) (lf 8855464095949909688410) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 61029808136231) (lf 6272613645666841002010) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 14630469643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515657) (lf 1035927976699035702) (lf 1515657) (lf 1515657)) (node (lf 1035941177349128326) (lf 6125012661583527231496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090831) (lf 6494019617145101828134) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1543675923) (lf 139646433034264) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 981890277923422272) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 7010429357724455305228) (lf 16040714439) (lf 16040714439)) (node (lf 16712130777) (lf 972888582535184458) (lf 16712130777) (lf 16712130777))) (node (node (lf 120409073885339) (lf 1116978477548503068) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841239) (lf 1080989262411497544) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601361141784) (lf 7969669061156398088212) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3244321))) (node (node (node (lf 872488965) (lf 126452897726488) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 9150422829054728552500) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624272032) (lf 136355146301546) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143297191) (lf 8781442897289941483546) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 10469212184) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 128655075131446) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385855918090) (lf 8781388844198808289288) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9372026984762365821102) (lf 7674728331454972461094) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801122323) (lf 1053962166686400536) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 8412697187890150195264) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823360118928) (lf 7674521151578461880332) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1148553160883421374) (lf 8781587032269226901566) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521223397517) (lf 125354795368476) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 1035940071327039564) (lf 12953526453) (lf 12953526453)) (node (lf 999919527894007962) (lf 7969741118750436147220) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326251))) (node (node (node (lf 13221601413) (lf 98965375320116) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 1080962874132299828) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 9150666050922397696102) (lf 15235375299) (lf 15235375299)) (node (lf 60480320979018) (lf 936849888300892192) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433739) (lf 1035926877187244056) (lf 1433739) (lf 1433739)) (node (lf 24741830492172) (lf 8486367067296275890234) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633099844) (lf 8781442887394336833544) (lf 43985633099844) (lf 43985633099844)) (node (lf 811091) (lf 7969876238833885413418) (lf 811091) (lf 811091))) (node (node (lf 98966516703364) (lf 774704902646890524) (lf 98966516703364) (lf 98966516703364)) (node (lf 12550840499) (lf 9372062987713613070400) (lf 12550840499) (lf 12550840499)) (node (lf 46734747664404) (lf 7231844329804901122060) (lf 46734747664404) (lf 46734747664404)) (lf 3178765)) (node (node (lf 6375596059) (lf 819749695013699628) (lf 6375596059) (lf 6375596059)) (node (lf 104466155389082) (lf 9372062994310682837068) (lf 104466155389082) (lf 104466155389082)) (node (lf 17114587295) (lf 6051225692985136201750) (lf 17114587295) (lf 17114587295)) (lf 3162439))) (node (node (node (lf 9740205138888510980100) (lf 5637734411) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 837769591081353270) (lf 12416508069) (lf 12416508069)) (node (lf 125358017388738) (lf 8781280757807751200776) (lf 125358017388738) (lf 125358017388738)) (node (lf 62129856929871) (lf 7674611236765148987428) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957257) (lf 1026922976333217816) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1080966172667183162) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 7969876220142187741192) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 882809992917844030) (lf 8523800631) (lf 8523800631))) (node (node (lf 48929945346057) (lf 9371765730346996776988) (lf 48929945346057) (lf 48929945346057)) (node (lf 101167217918116) (lf 136347495596104) (lf 101167217918116) (lf 101167217918116)) (node (lf 16577716375) (lf 7969786150348663422988) (lf 16577716375) (lf 16577716375)) (lf 3293461)) (node (node (lf 35736342732825) (lf 1026915279751938092) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691405471) (lf 1117019159478976596) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442819) (lf 7453250300183650320406) (lf 15772442819) (lf 15772442819)) (lf 3178841))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 286725) (lf 286725)) (node (lf 10625612834976808763408) (lf 918828887621337132) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 140200686117039) (lf 1117024657037197396) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778798116) (lf 7969786155846221561878) (lf 6778798116) (lf 6778798116))) (node (node (lf 106507) (lf 1138760) (lf 106507) (lf 106507)) (node (lf 1515687) (lf 9150422830154240180278) (lf 1515687) (lf 1515687)) (node (lf 125358017388676) (lf 828743704423596040) (lf 125358017388676) (lf 125358017388676)) (node (lf 61030076833871) (lf 855785095276511268) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715085) (lf 1116998268757737496) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 128655343566906) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 7969903241739952013320) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 891820490707484740) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 864776895194464284) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 1053962166686400584) (lf 1499191) (lf 1499191)) (node (lf 1108004269683425430) (lf 936849886958714892) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3277079))) (node (node (node (lf 1138823) (lf 85763786211339) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 9150638997438796218412) (lf 12013838499) (lf 12013838499)) (node (lf 35738356162593) (lf 9372063002007264231514) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007335) (lf 6272631660065350516762) (lf 15504007335) (lf 15504007335))) (node (node (lf 112711552868493) (lf 15301640203) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 918834385179476022) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 7453178234893030866952) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735727) (lf 7674638259462424887334) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403094675) (lf 1117004865827602456) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 1080969471201968192) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418185) (lf 7969660049559096819724) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826908110942) (lf 999917876880851032) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 8043618171440365453450) (lf 1026906483659014172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651925158) (lf 1117019159478976584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 7305604288900155785236) (lf 50033349713947) (lf 50033349713947)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 10469212171) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 981883680853655604) (lf 12148056227) (lf 12148056227)) (node (lf 5033730115) (lf 8634112179761805312100) (lf 5033730115) (lf 5033730115)) (node (lf 1892581) (lf 828753601639006240) (lf 1892581) (lf 1892581))) (node (node (lf 385031) (lf 1116978477548142616) (lf 385031) (lf 385031)) (node (lf 6862972516324592599178) (lf 9150611981338590085174) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314768067) (lf 7969741112153366380552) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584202832) (lf 7969930279830390702118) (lf 7584202832) (lf 7584202832))) (node (node (lf 46732801122309) (lf 16107044888) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460881) (lf 125357211287616) (lf 12953460881) (lf 12953460881)) (node (lf 6107586627) (lf 6493947545257412608012) (lf 6107586627) (lf 6107586627)) (node (lf 3252619) (lf 7969930296323065118788) (lf 3252619) (lf 3252619))) (node (node (lf 10805813397) (lf 9150611967044938924060) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 8412697194487219961932) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 882806691967041556) (lf 1826911) (lf 1826911)) (lf 3309873))) (node (node (node (lf 73735) (lf 1035927979182309430) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 8486484157588052852788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 5460866824533992112136) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411962027) (lf 8781505950983259668512) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433759) (lf 864791188308672536) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 12482838586) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980293) (lf 936849886690279432) (lf 13758980293) (lf 13758980293)) (node (lf 2023635) (lf 936849889374634032) (lf 2023635) (lf 2023635))) (node (node (lf 10256632912558071889926) (lf 8043591149838238384156) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388627) (lf 1035940071326974024) (lf 12282388627) (lf 12282388627)) (node (lf 14967054535) (lf 7969732107153134878732) (lf 14967054535) (lf 14967054535)) (lf 3326221)) (node (node (lf 10805829783) (lf 9150422824656682041388) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956091) (lf 15435874388) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 8781343815899115896854) (lf 6778806339) (lf 6778806339)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 88521290514576) (lf 1116987273641623596) (lf 88521290514576) (lf 88521290514576)) (node (lf 140200551866551) (lf 126458467762266) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789605) (lf 891813891356016662) (lf 15369789605) (lf 15369789605))) (node (node (lf 1155211) (lf 13691347020) (lf 1155211) (lf 1155211)) (node (lf 1450149) (lf 8412580088802280210486) (lf 1450149) (lf 1450149)) (node (lf 98531217785703672605851654) (lf 6272568599774962565128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291503) (lf 972878685588357156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456905) (lf 119852807815192) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 9150611983537613340730) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 5682263784414951669772) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 999906881764573252) (lf 16577781943) (lf 16577781943))) (node (node (lf 85231410240267290920763402) (lf 85767544700956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531458844581576742) (lf 15301640264) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 66526426865737) (lf 7674701295563557027852) (lf 66526426865737) (lf 66526426865737)) (lf 3195163))) (node (node (node (lf 1335435) (lf 100064886702104) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 7527091336166825705524) (lf 15235080355) (lf 15235080355)) (node (lf 4362469408) (lf 136354743648356) (lf 4362469408) (lf 4362469408)) (node (lf 16577781959) (lf 6494001596149522546714) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 16643981323) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 12214501430) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 7453205256490795139080) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773485263) (lf 909828290939273254) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013723795) (lf 126450682986520) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 8412634137495366893632) (lf 11879702701) (lf 11879702701)) (node (lf 12396716465226540220432) (lf 6051207673089068548108) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140204310388959) (lf 7674728344649111994430) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888236557) (lf 1144000075715477532) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 1144042956669141064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033282596890) (lf 7231844334202947633172) (lf 50033282596890) (lf 50033282596890)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 819749699509993516) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 1116991671688036404) (lf 11611185285) (lf 11611185285)) (node (lf 13624713411) (lf 8855491123045232099428) (lf 13624713411) (lf 13624713411)) (node (lf 16712081637) (lf 7010555469509138186272) (lf 16712081637) (lf 16712081637))) (node (node (lf 81605370723245044590002182) (lf 981879282806915096) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 9150639002936354357302) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 7231889363602151653384) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194289) (lf 7969786166841337839658) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516339626131) (lf 1080989262411497496) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 9150611986836148224064) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 7305604284502109274124) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 8781623070961850581072) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 810742495758942252) (lf 1302559) (lf 1302559)) (node (lf 34088820228122) (lf 131955086458956) (lf 34088820228122) (lf 34088820228122)) (node (lf 1576329145188204574) (lf 972878684514615316) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3309887))) (node (node (node (lf 1122439) (lf 1116994971498381370) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 9371927873127721943092) (lf 11745419427) (lf 11745419427)) (node (lf 55530505150469) (lf 6051162634893771505672) (lf 55530505150469) (lf 55530505150469)) (node (lf 130857656139946) (lf 7969930276531855818784) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1187857) (lf 1026920777309929496) (lf 1187857) (lf 1187857)) (node (lf 96768634421388) (lf 1080966172667084858) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724033677) (lf 7231979435594699227144) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 7969849220534656024624) (lf 1728691) (lf 1728691))) (node (node (lf 12282224791) (lf 9150395794262824747036) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 1144026463994478664) (lf 1482805) (lf 1482805)) (node (lf 14564253847) (lf 7674593209172499939340) (lf 14564253847) (lf 14564253847)) (lf 3260687)) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705591) (lf 17046683732) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 6493992586751244533782) (lf 15504023779) (lf 15504023779)) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 105563922071696) (lf 125355869110316) (lf 105563922071696) (lf 105563922071696)) (node (lf 140200551833759) (lf 139652607492186) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 7969876227838769135638) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 688139) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 100061195862070) (lf 12416589961) (lf 12416589961)) (node (lf 13893165251) (lf 7969669054559328321544) (lf 13893165251) (lf 13893165251)) (node (lf 110621361574202983892762670) (lf 7969876235535350530084) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027202705) (lf 128649974579224) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 9372062984415078187066) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 6272559594774731063308) (lf 14966972619) (lf 14966972619)) (node (lf 991350) (lf 999907981276201030) (lf 991350) (lf 991350))) (node (node (lf 102815008792731) (lf 1035913683047874588) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 16643981384) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549287205720621080) (lf 8781559983183671934988) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3326235))) (node (node (node (lf 1597603) (lf 119856096296984) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 9150404814656219037748) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 136354877866086) (lf 106115288670369) (lf 106115288670369)) (node (lf 127008828350631) (lf 7674611231267590848538) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980775231620) (lf 837755296490422296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361732267) (lf 8412697182392592056374) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979623499) (lf 6493992579054663139336) (lf 58829979623499) (lf 58829979623499)) (node (lf 9372026984762366017742) (lf 1071957877524906022) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 139646433132568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 1116998268757901376) (lf 16174686383) (lf 16174686383)) (node (lf 131955422773452) (lf 828744804203675660) (lf 131955422773452) (lf 131955422773452)) (node (lf 140204243271902) (lf 7969885257028256448574) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 15944663597068) (lf 8634058096983858167836) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526455) (lf 981896874993287244) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 6493992585651732906004) (lf 122610245066955) (lf 122610245066955)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 819754097556504628) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 12080283700) (lf 15369281669) (lf 15369281669)) (node (lf 14161600707) (lf 9372063007504822370404) (lf 14161600707) (lf 14161600707)) (node (lf 136355549855972) (lf 855785095008075808) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1433745) (lf 98960878764056) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 864793388674187322) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 7231916385199915925512) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 7453340383171314171946) (lf 974947) (lf 974947))) (node (node (lf 98966516703378) (lf 1117021358502264856) (lf 98966516703378) (lf 98966516703378)) (node (lf 3557187603) (lf 9371981922920320254016) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 6272613637970259607564) (lf 48933972254741) (lf 48933972254741)) (lf 3260681)) (node (node (lf 6375612447) (lf 9150395803058917769260) (lf 6375612447) (lf 6375612447)) (node (lf 102816351084699) (lf 9150611993433217990732) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612367) (lf 7969876226739257507860) (lf 140202699612367) (lf 140202699612367)) (lf 3227973))) (node (node (node (lf 1122313) (lf 1144019867797536832) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 136351522422836) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115943859833552900) (lf 7674476113383164837896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1957999) (lf 8781397866791225835556) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 864793387331960856) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 8412634134196832010298) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 8781505937789120135176) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 7969930285327948841008) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 819740898920677404) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557064724) (lf 126450682986568) (lf 3557064724) (lf 3557064724)) (node (lf 14161600663) (lf 7969759128750899150860) (lf 14161600663) (lf 14161600663)) (lf 3195157)) (node (node (lf 14966841503) (lf 94563637723180) (lf 14966841503) (lf 14966841503)) (node (lf 96114251522628260181950494) (lf 1144039658134208596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772475619) (lf 828753600967917590) (lf 15772475619) (lf 15772475619)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 3422855203) (lf 8855464070661142249516) (lf 3422855203) (lf 3422855203)) (node (lf 9371810785588751483038) (lf 9150612001129799385178) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 531485236082262086) (lf 828750302701420570) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 81000834017446539126980612) (lf 14630871130) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 1053942375476953142) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453701) (lf 6272586614173472079880) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090799) (lf 828755801064947750) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812111379) (lf 112155823800344) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 12885491776) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 7231790286609372577804) (lf 16040845519) (lf 16040845519)) (node (lf 16711884985) (lf 1071967774337515594) (lf 16711884985) (lf 16711884985))) (node (node (lf 120409073868947) (lf 1144000075715379228) (lf 120409073868947) (lf 120409073868947)) (node (lf 100617327796375) (lf 1117018059967332424) (lf 100617327796375) (lf 100617327796375)) (node (lf 2031833) (lf 6272586620770541846548) (lf 2031833) (lf 2031833)) (lf 3277089))) (node (node (node (lf 1409359877) (lf 136348770959384) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 864790089333997620) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115624206496) (lf 139653681234026) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805189808295) (lf 855785094605422618) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385041) (lf 1026906483658555416) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 136351656640566) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385788735498) (lf 6494001586253917896712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762097385646) (lf 7969876236634862157862) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 29139004497941) (lf 1144034160575987736) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 8486484164185122619456) (lf 16174686381) (lf 16174686381)) (node (lf 131955422773392) (lf 7969669056758351577100) (lf 131955422773392) (lf 131955422773392)) (node (lf 3162371) (lf 8191327250706466537534) (lf 3162371) (lf 3162371))) (node (node (lf 10805813403) (lf 126454307012636) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184565) (lf 1053954470104957004) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794253) (lf 6494019607249497178132) (lf 1794253) (lf 1794253)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 1053941278180196404) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1116991671688134708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 9372063008604333998182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 60480320978986) (lf 972878685319921696) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695883) (lf 1080962874132037656) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 9150449853951027707962) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336164282380) (lf 855785093397463048) (lf 42336164282380) (lf 42336164282380)) (node (lf 811059) (lf 7969903260431649685546) (lf 811059) (lf 811059))) (node (node (lf 30238247673875) (lf 8043555121041219354652) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 112155823800392) (lf 12148170915) (lf 12148170915)) (node (lf 48384216432660) (lf 7305631306099873546252) (lf 48384216432660) (lf 48384216432660)) (lf 3195149)) (node (node (lf 4228112407) (lf 9150404810258172526636) (lf 4228112407) (lf 4228112407)) (node (lf 102816283967642) (lf 14630469716) (lf 102816283967642) (lf 102816283967642)) (node (lf 1144036915530023070) (lf 6272586621870053474326) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3211591))) (node (node (node (lf 9740205143286557491204) (lf 9328820296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368229) (lf 837769591886659638) (lf 1368229) (lf 1368229)) (node (lf 112163408068740) (lf 5534689829625983565832) (lf 112163408068740) (lf 112163408068740)) (node (lf 69826572574823) (lf 7969759141945038684196) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288604689) (lf 1116994970222805016) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1116994970223018042) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 8781532959386884407304) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 891817192172601406) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 7084387479601361141788) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167217918100) (lf 139646433132616) (lf 101167217918100) (lf 101167217918100)) (node (lf 16577519767) (lf 855785093665898508) (lf 16577519767) (lf 16577519767)) (lf 3326229)) (node (node (lf 35736342732817) (lf 1035922479140896812) (lf 35736342732817) (lf 35736342732817)) (node (lf 140200686117051) (lf 1144040757645852756) (lf 140200686117051) (lf 140200686117051)) (node (lf 15772442787) (lf 7674611229068567592982) (lf 15772442787) (lf 15772442787)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p37021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfac4bf50dd866a03b286dc33701d91dee40a877aa1b3129c86bc6c50a5943562138200a1a7112c80f50d1867a03b2867c08b0e8d43363ee8750a1971e3c3ef50b180ce42c283fd07f040d432622590a0a06740cc0674ff985f63fe2863c7df0fd7207c3f550c581260c1c07644cd812a13323b4c067019e1da440e875100fa001c7fe4345868a03b23f0c113041d1db606787690eda207440d87510fc201ec004848ca17b033c3b4876d103a206c3a887e1217a1232861c3a10845134604a84d0a18301cc18480eca17f12b429540818102417682e8206a173076c04490b8a17b002403e50bb87161eba85cc123216f0e2c3a350b5807a027a859c7550f6d42c61968faf1ff142b627c8067089642b2857c067215b129c24750ab8fe214b23b9c773019d42a639285d0a14f1c941fb50a5819e1da440e875100f9428e033817902c9428632d84bea13f1d543fa509d8ed2033a7f9cff306593ff67fe8266a137113423f509380ce424a84cc7550f85425e07c909580ce0202849c04100f142460bc80f905ea1eba847c067205140fe31e858aa017109c19647af80ce40fc40787af04ca0054003900aa07f019c3ac8789207d40ce819826aa11b019c0bc81688f9b20543e65013819e404c103508ba06a1e4280cc01b019e40643a147bb901e1eea844c0eb0a7d1f5e40d87d6a10f049483447e78fa21f9a817d02f019d1dae3b580cea0370f24067901b031d3dfe06785311efe1da2842c06701e2026c03d90838eaa1d82156c3c90559420604582aca0ff40d43ce507d902a1ee283dc7fb0fa21d9a83cc7bb101e1d92828c08f02120b94828474d8e9a1fea83bc54520eb164c2ad47718ee2033a7d6c35506e51ece3d98fad065141ce13d83a6a0e307bc211502d820e40b23bbc777103e1d4a837c5450dc541b628980eca0d7147c2ef474f820a1d3a7f7c0d501b63fba834c07103e60e640b85067821a0832832c35506e1418e06790190f69418640e87b2a0bf206c3d5505d8f3a1d5640d8754a0a701ac829505b82f208023a3c0690e8d416608a82148f0b03a42114747819e1db43a3878502d5415e3da9039065541560298f8aa0a700fc03c475f903e1d7a7facff50655414602d80aea087022c035822120860abc3d4904f903e1ed2819d0330f5541360359042a09707440d780cf013a40be3b4881d0eb91e9e07a82d906551d3e0478051015d1d36067874f0ee51d063d387af0e821d343a887e5205d41263b680cea05f40bc03e504790361f82822c7af101e1f92821c22104cd41062258494a07f01e40028162a07b026c194903b8ebe40e640f87c0a06f025428680eca06340c4067503590361e12819c81b0ed940c63b78fa302c51f1e3a687c6a05f0024247502d811e07147f74781903a1e02808c069202140ae034804101f205e4814c0791fe3033c7f88750a04f20543c95007a00e1e9a812c1d902c5408e18a83aaa04320743d3478f903e1e3a3eec81d0fb9407e067876d0e8e1f84246501d819e406e3c79019903e1daa80bc435083d40563cc8202a0273fc43cc41a581220692808c123201f033c3b687470f0a0592806c12502e11e1e3c388150f59402e0b1807920131e04803c81d0ea1401610081490f371e6c801c81f0eed3fee0498ffa9f3302547cc50018e9a1eba7ffc5e50cb93ff63d780cf0e9a1dc27fdc311059506a604881a89ff3088413241a9825a06a27fbc3291feb033c7f9c7bf1fe320743b44fef80b202ba7f6c0d51fd7035c2114fe98dea1ca27f3c6fb0e513f9612a8fb49fc702440d4441d8dea1c5a20dc41d01ce106a7f0c0e9083d08be3508738845b08b411786f09fbf1bdc38a4fdd831206d27edc31d08513f661ad837e9faf1c141dc87209fab08a401c4fd38a8a16aa395c6fd0e553f461e187209f9f14d436a4fcd8e021ce27e5c3db07ba0da41644339869a0ce40764fc9806600d43004fc784660c4c1644fc586220b1a2a4c30f059115062a2854908e6006c3e9881d0e7d14de29b80d90a813f0e37e83eb071d3f06010803508fd364e6c982d91de53efe1ed83df0126089418882c89f7b0ffc1ed4fbb8af615cc09b4fb98422083c0f4843a8b1311542c44fb7812a145422a84d09f6b0ef41be4fb3824a054a7d8c6250de13ebe3d38fad903a1efa7d5c0d501b2177c38485869f530364074820e9f3b3e742c34fa780ea1c3424e4fa58fc63e8e40a87869f431274312862f0de13e7e1ae837c9f3b07ac38485de9f37037c07280388453089c11486f09f33145c2684f978e3e167a042c06f022a02127cac10d03ce08327c9c51f01d93e4637286eb0b093e3e27c852e9f1b04340f3820e9f1704347c4c06f0109201e40e8806842f04940aa4211842e03541084f878e021c827c2c5110a7d3e0e089834e9f0314ac3ee8f7f903a1fc27bec30d0d7d162604a85150991160e2c486e70b053dee288853f01aa177a7bcc1eb041d3dae04a844f1ed53dde2878f7580ea113424e4f738a1e14fa7b8c1eb0a22177a7b7c06f0a1e12727b6c06f022202127b5c4e10a1a13227b4c54d0a9e1bbc1be824b84ba092c01c4f67896e16a27b2c31305953d8e11582c69ec312dc3304f5f896e16ba7aec13503451c6637c87189eb71c6436d83709eb30c943654f5786b20f8c1e54f5584560c3c13c4f53864a0b6a7a8c52717a1) (ReplayFast.packedGroup 6 0x40b621b902d038a016417291a6a3e710d410a51f1822608528f7c0e7042947b6385873688af116422b86f0a3d7079c10a51e981160bf483187730032479e3f3848ca037022c17e901aa0c7022c17e83c920c547961c5811d1ff21e1c0b151e3a25611fa8f0c50f0939477e3528736a00f086c849900704c947761ad837ca3b7187425387412099365e27f8d96a3b313f440851d780e207cc07651d5807a12b426d91d380f64746841809ca39f07d40b851cd835e080a8e5c6af0e6d47262188418a38f1b0c34850158f0240528e2c69b0ce145a617d8221011601ac824877120be1eec8b451c386761d3a875c07121d547060298f88a37f03c401e8078a37b0bfc82451bb81d614e28dcc5a1032946de0fb8418a36b0f240ed818ea367107c8d8c421235f0d8c1ef51ad87fa03b28d5c30b03ee43828d4c1f71f25469e0aa815d02520df28d2c6bf0d7a468e2fb8672a3431114246519f8d3a03b28cec06308fd444e0f980712225466e30b849ca33344ac24151918a3e46428cbc3a3073a1bc27c9c3191f2546562f88672a3271de43b051918e6a45c28c7c10522a946363c68190a26b0b5c89a518b8832035c10a5175a2ea0522899c0ff03660114899518989b60272899c2d52265461e3c0914ca30b05947d18748a3070724083820ca303143c29c517f86aa0f2a8bec10b039613c4058517b896242528bcc359079945de004848ca2eb1e043ba517390224052855c811215545c618c86bea2df053c1238038a2db155c0a5516b82ca422c0c85157a2ae10628b4c26505660e1c8b3c3c7083145962bb8fa0a247448c84a4793831e1e4c1595163878e063a8b0c75500f9457e28e8f74a24f03ec2589126a16703ec17982d3216545768328148a2b710cc10a515988361064384915786321cda8aac0511f11454e222848ea24b10cc89251518e121cda8a7c1f3201945360ec812302c9415e1799057055d452e3f8852aa2933e8c0b251478e6a0c642105145806604bc1bf825ea2870f1c2128418a2831d5403c513f821613bc059513d8c2644ee2268482a27301e489bc7510f022072859c21d00820abc8598078a07b00fc03c87570f3e080a3d9c2d505e6022c81e80070f6544d6023821d2267026c83c82aea26340d40b2512f822a083a896d00900f144ae22984510de144a60ee8810a24f1b1427f852ca24b07a410a51238ea21e040b2512185ea447e07a804705b240f287ec1150a71438e29384dca1b315142338558a1931eb47d1816aa17f05e481243ad8e220e9a1d2c3a50dd20eb285cd045091d42d6091816a8103019c04047b385e61eca825c02521f940f6043903c92ff021c4bf4ffd80d63ff2819c06b2065151e079904a8a83151c2a04fa180ea3e82858c10321b142be17a90b08e8301b43a0502b83a640aa156c08b055942a607e90bea14713f4298500b85ee402a850c08d2141427604690c8a123142c8545085860242e2820c5032081410e04390849f73170c7dc481f80ea438a40ec1d32145206e0e99090903313ec8574817810e42d240ac2fb208501f6033807c80f3019c03c407f80ce01fa03dc06700f5063e044818e84cb01ac132409f810e027a051c08701450abe04582ae832302240c8419581120652248c06d0921123e036848e8137021c04d44bb811a12ea246c06d091912560368494892701b4249426980d609a2136c06b04d909ae035826a82d701a40b5416580d205920b3c06902cd05a6034816882c701a40b144b9811a12e225ec08d09790276043809c8143021c05042b381160aca25fc08d097d0ac604582b0832702240c9474590361d12400c81b10011de640d87789023207484e473f903a1cfa3f4c81d0fd11f463e88818901f1f4440848058fa220123fdc7d10ff51f6e3e887da901b203c40b47a5901e1e92401c81510191f5640a88028f3f20543cf4743903e1d0a3d1c81f0fa91d2e40f87a280371d2c00d47498e92006a3a2c74500351d0e3a1801a8e7f1cfc00d511d8792076c17e83f09ff301ac7fc5025824601a4812511b80be054a885c1d122153f1e0498fc68a93024c2a44fc581263f1288cc1111ee5445e08a8f848993025426440b7811e02da059c08f0165132e04a84ca899f0254267427980e609e2167c093059d0b1e04982c68593024c16442cb81260b2a7b1c0931ec50b3604982cc893b01d424e417180e205c2058c08f016102be04780ae816b023c05a4f5d81223d720d1c0910345068604881a0834f02440d3511580ae3e2a7aac0731ea9444e18c906c8f671ecc15751118dfe1b8a887c185040544360f3900d80e24032885c089023e06b40c7408189620202884c5fd0071441e277853aa20b0f141498382a20706ac0aa505381f6414a880c1ab041d43fe03881e702e140e617b80ff084e0ca23dad0390f6943f601a815aa1eb022487a50fb8d9a14fa87cc1150a7d43de81a87caa1eb06543c982b2a0fb152c2de4793a0fa1e4a3e7c80f0f9d1eae3d5881b0f951fbe3e887eea1e71d743c6c81d0f1943c604380f505b2011c04d50ef812207c487050ed80e6079c1cd8170a1d7079c07650e9806e1212831d06305653d960498f64a1cf015c7b64ff386261b02067c0cf0d8a3fca872c5a70dc5099e03582668edf1dbc06750e3822e143c07650e1822e437e28880ec92ff40bc04f497392e6)) (q (ReplayFast.packedGroup 6 0x35c0778115020e108414385251936451c2e982110356323c7028ea71df23b340ec8123193e0bec1108791204e1dbc3c9905f0d0e4132647cca50246327c947902702fa1d8c6478567253235f477a8ca7807a135c04e4ca59bf634d46fa8e09007a0bec27f800d1c064a648ed8e00991b169425c452588660f140f480d708421c8c083811501de036487f8c77078e329c8a385d3042206ac2928c8d03b23292646cdf91a7a37fc17a8c8c990b0b546424ca580ce327c65290270ec6333c01e8ca8999f327c3c8905f204e048c0448d991ade35d46678221209a1dbc34387929953026c16a82d91b82328473e4525835602240338ca9007a33440ec8c9f0f22409c3c787550ec601f404e809b0a4a0b543b582f505f23a8a668c03d191e159c94c82930c9a12742268cbf00fa1d4c3af809d0136135c16c8df0997f12c42568e16995306ac0338cbf03b232a494c8c8e997f32fc667808920921dac82f878f193e34cc6988d411952413494c861d1a7132fe27d84ff197e4a646ca4ccf85e60bd46b44cbf89f2365a654cd331a62350469d82f3044213fc362865b05661a4c3e887bc994b047c6524ca788660f1487f8c9a994b05d49474ca180be0562634c7b9070e10cc37786e918ee0d741e2836b21fe31ec1e983d1078e1bb40f482150422035c0778115020e06ac6348c9b8e3e161264ac75d0135323601e82d50442321604d9079210131f631e827898d310848a385d30e3e161c94c8293050e31f46348d471c7638cc7178e3d1c520bec32d913498d331a417982f51c5931a66428d451c7238dc7138e35007a31a2642cc8d007a3212646cd551aa635446a1865b02fa42ca642c2d501361d843ae875520c201e4945817d1c5531f66968de31bce377c6f08de51bba00f417f8c698d8a40ea3dcc387086631dc1b590ff18f60f4c14e81e90f7231a48c18c6a98f707a48f84c7783d2462a634c089053a10cc0f483c707a2085410880ef022a041c0d58c6918e631c463b806903b2327c17990270ede13f427f8c7b228e31f263fc65b09751ee61c38c9b053a1ba4377843303d2085410880d701de045408981ab084210641e383d106ba0dac1b490ff18fe321464a87b91922335c64f80491917409c3b1809c8f7303bc16a82f301421ee4840928b0eba08843c68c9f191609f46464c9581de06ac1c380d708320f1c2108c7f190a325401d8063013a1d74830878d193e324464582f32515327e0ec8123031d325606880d3070e0f1401c844d191f1c7c2c34c85991e0764091818f204e1d8c04e803b008a05646424c7f835603642698c7f19a6135c26d8cd1199e113c2e084c898ff035c64a8c7f05e60bec17f8cbf19ba09e439a903e992b0b5416b8293196d31fe26980ef01b21ee484082b1002a001c32c809b0eba1e340c9818f0b4212dc0ec84cd19291ee607787b90f76409c3b2809b00760014022818f03b2056463f4c9b853a10cc0f492a3042a084406880d301ae03bc08a8113035610641e383d107a60dac1b48c9f1952328426b84db05aa0bcc6538ca51936113c3dd80390eca00ec04d52a3886607a410a821101ae03bc08981ab08320f1c1e883d3193e328416a82f3014241e464d52a186161062006c5050cb60bfc07b84d7013a1d7483087e9097612f400680192446062c159529f8a8a3d9a8a0d1410ec14a76841809aa2db01348b6529b81260c4407652998cde3eda94bc0fb00f14a462578557252201ea94ac13307a63f8c2e9841aa52704740918d0ea5231ddc0a54c9d82663f8a64dd28b2102326c110827d1939403e034900ea51f07648988791031d4a360318038a517087416b9080a51317e438786f0a50f036406b87350d791ed617983290f6a4202942c2f3043a0b4c157503b89ae0b6404f903b0655499628a9264a50707bc1ea831108314a061ea8fc4a4ff1c141da8720a4fb197c1f082a107b149ee08480b2a4f30a9c33d8edaa4ef071c21e527587f20d8c1ec52738616108a938c51f1ef949be2f18606a4db09341be415d824e06820abc15d0042055a935c67b0e5149a61da83a8a4cf0c44210526588aa1272243c7030e4111f623e8025090d498e1e08384a4c3017492fc4e924bb113c23f525b86a60dc292cc6ed0c29495e1ae83dea4ab09641c1525386ba0e0a928c7110b15493e38883a8a49b09541c2524b86a60fac1c8438186b60e02924c2bd07bd198633d8660a48f17c433652458112023491452438dea1c52920c349088148fe188841e868b17d42f9803886670ccc1a2523d8d4e03b291dc145036d48e6384873aa46f09541be5235857a19ba919c5d30e7548c615e83d8a45f0894164522d867610ea915c5e50cc548a62a285aea0e30c441ea9070a44f1c2439e522580d61f948239001209200441335223811a14144085221811e041c076521f80ba02c21fbc3c907ed48763af87dea437123c90cd0cd00f9485e0f5811521bd485603490411f4a05aa909c1b3013548462fb866ca41f433403d520d80a202c2905c12d21fd48260f6812d0341481e2dc8f5ca40b1c2439c520382660d740d0520183da05c28ffc1df0716058a8fec12703ca06ec0d051fb81ee012426d809ea0af0b4c10e9056a38740b48e151f383ce47ca8e1c1c504213e568e18f94a3f31b4429f51098bfe44228fbc6330c721bc28fac1c70419) (q (ReplayFast.packedGroup 6 0x1102015c4ad02ea383200ec0e10e3e01bc015801d0ca603942418883112a22942358ce081cb039432980e10e3e00ac00e84831d36220a0afc16102be406274dc0751c33129c2568f069be71d443ee848c907b487404e48398286157a070cdf301ca220c24383c301c2034c10a807500de00ac00e8653107220f4681849f090633f241ec07500e2129c70c81791cd52086849875104c62042072d2af25764a9407280e101a601d4039807100de085414c82930c9a195429f8df31a16386c7638f4b1d3639bc77b817911060bd4410883d091640aa6f9d2bd107132ee6f98cbb02f2391295ec8950b22220a95dc3c325494ae637d867f0e4d4ade674817b19254ad60b98c92a5674acc0bc817f1b354ace6d581751bd14ac6864826c8e570fac39552af8e3e4a92956c11d201d1dde3bb8078a557170c23f52a987fe10fa953c25924b349641be52a58056007432a865309060394069853f00ea01bc7898ce71e16128c44152a38eae1f8c253848d001201ea947d00902d14a2e17a8ffc8e831d04133527986c60f6a879c0f703ba06c42d2918921e6415a907c445094212328edc21b23170c0c13351838a5645868b087f4a2d73e6c24e51358a3a1272861c5f70ce942d618a90c2a167036406b87350d81429e2749079889e132282bc11f03620642642c70b0e711e5617c80f5209116e62dc8fe2855b0f2416a82ad031e001400a8c84855b1e5481387bb0ec60ab4003809aa07f16940ca503b83c60c148534c8585e6321277cc1d921693bd603481e10ee13b5e2a6845d0de13b362dd85889d970bec1364ea783be05aa751c1d9024606b40b9916a94b325a437849a783fa10aa4b4c5190cca117426548db91b625a445f8143134d25a609f81451259236e46d896902822962350c6a11d431c1c39b4e9d8e221bc2741c70507761c8273dc46b1ce717943024e2f8e16101439d4e2788d218126ffc6071b531b5c38b4d7b83d24a6a2aac6dd0aaa18226b9c5e30c0935c638885809ad319e42f4865c9acb0fac2154d4788760c743644d4399823aac2518eac91533a7c757865b1d6d223e047809304b20bb2443c24d0709219e377837c905f20bc43648658dfe17a4371422f8e0e08ba431c6f307c21ce2424c35907de37c2417c82f109222c2427c2d91ae1212621b8849090e213c2c685c31132221c44f90d9111d2126424843701b60344016801f109e083c0aa8e2f0312227a42fc46d0c15215e29386c690a7193413c484f886e037406d80d11c661704211820f087921361f79278906b11b4302482f913220ec2c9871910c920ae6d58da1035e346a21bc43710da37fc42783bd109a20ac1ac8853105b050c1b9482986a60dca21bc86d1c3a0ef4414843710ae20bc4168fac886f0ef471384370866217c0478093106a218c143886705b234cc1c58d6890cf37ec1c58e9c90c7023c0498ecb05b235ca42ec695101a1dc241ac3bd1c4e10dc219885f01262174143883490bb025404982d1003e00bc12f919504fa389c21985c30b822174447485f85a20254047801f012600bc15388630792355c42f887690c70a9c1688095003e024c0178d471a86217e12f919520ca217a414c82901b603441074829877a218c4144841847a4192414c84110523eb2431c3c311620ef4016801f02a6218c1538095012622a433985f70e2e1be437b88669aaf0b5c1698d7a9a8f023c04882d705a6351a43bcd6505aa3a0a431c09310ee218c0d781b11b51218e43b808f0126345c0d68d5690bb02540498865113e37f44544843896e197241ace7b1bda0e2c739482d8286218a414c829108620b40a288349087050409f885c905320a44208143108539f60a283729bfb0a9c25b8ed71bfa0e2c7504e298286156a713c08f005a007c04881590399350e04780930122350c71382d51c5138f6047809305d538ee047809305d9387606d802d02e1367e2e385aa9a8b188c3784877811e024c0488d451c3a06cc6cf486b854e3872430c87710d60f9c430487787c60fbc43b4dff8126023c6ff4e398df21c5a71bc08f01260d0c1754e3586b237c2719c0950122152c2e985bc9c43025404991c49bff0cec1754dad8bca181a6adc24d05d9352e6a58dff1b5a06c46ad4d4b9a963882717c08f0122387c6a481b31b4138b61ac8e2a8e7f088439f4e2b83120f32704c03d00f6420c40b4e0586b20dca701c5450ab538062a285589b471a6c36a4d4b9b4606cc6a54dff835a06bc68e45a78b4e17843714df980ba02ca6fac6851fcd37c615383ca9bcf08c411986f09bcb1bc411983de9bc7022c17987709bc314042258495218e12fa6efc45108fd3776282844b0c3a12526e0c4cb0b7e13426ccc08d0a0620426cbc0f501fe31b26cac17d02d135d608482e1016535be0f783d5034135560898d5383d203b26a8c1131a8307ac0764d3d9e1a12b47904d3b9b9a12b46e34d39860e0b7c698c225058d34b60f4830b086a106266ec0551f11334e33f8bb099a317943044ccfa53603b404883de9953135c26a8d1e994b0c942144c9b889614042548c8fa41e123263dcd2702fa343263bc64d093931a628e87368f7304540838d248f27159c22c87370c661272292c43303d20e1c3dc8c690a4a0852343c65b20ad1496044806708661bbc3748c7706ba0f141b590ff18f60f441e386ed03d2) (ReplayFast.packedGroup 6 0x15241ec540d87be0f6c18882c8a8171bb41ec41b7827e06daa04c0610901501e38686f0a80b31149f18c36a8070fac2145375a6ea0b22a00c42107b14ffe1b583d8a7fb11b42358b68a6eb17d49ba53fb80c6120a9efc27727bd4fe61a883d8a7ef00cc16448e38282238a8d8c1a323620f729fac1710b154fce1b1927507f21c141dc8549074d3f6e1f08fdaa7e30d2421d53ef8e1e0eaa86dc34b21b54fb63808736a7d7016c05b53e9847a36b29f3c23d24b5413611e904d0e36155c66853e588da48ac26f82d7265d4f8e2f486850cb9217e11e885ea7c30d8c1fc83daa7bf1c3c9a353dd847a4cba9edc33f05d14f6611b93d7863a0ba29eac5e510694f4e4148abea7a311b49e7c14527894f3608580b0a7970f84214537b8a1a4dea7dec6e91f794f2604b82eea78f103c385873aa78b4d6c2ae53c388aa145426553c184a20ba29dfc44f26d146c60d191b0a6934d2439d53bd8112021c91d4875884e1c9443a53bb8e121bc29dcc1fd12814ede0748420a76b03a40b853b386224ec60f7841ea75f00d401281588cc71b5c3314c198d0a30629d6c54d00714eae0a19076a7530cfc17753a78dfa0fac39453a58b1e490a9d1c1451f594e7e28c8313273d4d369a68662a7431c1c320539f859e00dc268539d8b2625129cdc3e10e514e661d4939783da04b40d153958b1a156a960d2c10e2d4e4e76b84d0a72311842ae538f8e3e32aa9b3c33b26cd4e362f1938b86a644429c3d38718014e2638186f0a70f19fc5fc4ba58cf61a145d24c358cf61a1461a4bfb8cf61a145fd5385828a050c464538380720dac9c0c54f0de14dfe2a7816d24a142ae08190aa9a7b34f4674537d8a664dee28c86d4a6f30d041774bff8cf22ffa9bbc3e122fd4dd61128614a6e70cec177532ba6562eaa9b8c1450ab5096e23d825b0c29374e14c82ee9b8b37146e987251ba14dbe33f8fe6a6db0794076536b8286051445e536984a218529b3c25105dd08ae115830f059d4d96380873aa6c7049c0ad536183ca084a9afc33d05dd4d762ad935b8dc20dca98cc3130d79460e07e9182855b0bdc15647938ada1e4a8b7c25322dd406e0ed901aa0c7076c831408181fa02028a2c12522894bb628c9318a5a703fc97652a38df64b4a6abc0fd254521de6ab88768f2b021c3ca535988d235ca887c0f9221d4d5e27e85cea52b07dc94a521583c248521fbc2fd07ed47960ef91e4a2670bcc89947b381ea1eca858c4ff216142be07d90ae9f27023c7c9529783ca4a5a8f9c11323e54b7e02392dea07f077481f518981ee46226aac30b1aa9484e0229212a3ab03dc8ea50a38202428a805c0ff2015428628290a0a13b140484e509183c64242820c06d2081410e01e9042a63f13e498f531783e24c5a9aac1f125fd4b9e02292e6a16b07cc85a4d9781f6365a63ec31718f9451e0fb9146a40304b4900524d877a493240bc0f1102d4d4e1ae83d88b7307c42dc520783e2481a8bec05922f93f1e3338fc69ec70c3c7b153518c9612729a7c61d0e814d3636e85aea697147c18980eca6931ba41ec42dd847a0b729a3c363074d4d161ff8738a6871014642476d8eda000c0098c8ea6832044452c013091909a64528268a67f05e4952533d81f61d0299dc6ef07554ce6804807aa66f0d741ed533585a640e2999c519062619a435d4741914a1d02998c51f03ee1cd42ef4ecb84423b2a997c46d19a14cb69958ba90cf22eba995c67f0cf62e8a994c3df05be3efa993c7110af60eaa94ec03d253916e609a85b89f2701bc0828f92a64b086c1808264a41b04149065323942e11b4506532183e205722fdc5fb00714c7e22384d509714c761ef8422a63718ac89a53198cd237022a4c22b0a914a76078929d00f147b620f91ed08314c5e28b85bb0bbd4c560969068a62717f4260866ca52f06fc10746b9807e4a5a111c22304f11ade35b80eb0d714c4615e82e8a61f422c0ca530d8956136c07b84fb1f02483a985c44509f647ec3b09309a08e1232983c0571f114c161a986e2a31718748c552ed83664bb2981c1bd01614c063d48264a5ff16ec0d152fd89c614e297bc1d325ed4bee1c392829adb021c0468d6ca5f30be440852f781fe403a97ac25f053d4bce0e992f1823a0592977c1e102c94bb616c809aa5d70c9421752e3a5c614e289cc11d02fe03e401f9138a5d307ec19452e7836603cc04e52e58ef21e42879c04d21e5357e02280f31abd4b8e2e1820ea5c30e2c40d52df85b2027a96ec5c9101e1e2a3a6c74d0a5d4b6e3b992d9901e172296bc21b04c94b561538f56a5a719fc30f52d18cfe0fac7f34da18b4a3682967c6ef259b1ba42c552cb81f60bd4964c811201e1d440028078a58f129c79052c589623c4a961c2211ff9413611e8376915b0bec8264895a0be099a00ec01d115a22542c7871aa5831b6c1b952bf8dee1c5a95ec7e3208e3e8c824800f02c94aee37586e50b0d4abe2e181548a8f02242a352a5860242ea90ece0d02f239628c9c4a31e1540462788d809c4b450404e4d5f8366464a6a7cd4f1c4a06c46af4d4f836606b46a74c9984364a2a641c44b097132060ec901098db1bbc2c54c6b98d6320c63381af190131ae6358c6d03623262635c1b3035a31aa90dc23d0c15464e04e919302953a6e70c8ce2914b0064003921a81cb0d4c43240e18686)))) (q (q (ReplayFast.packedGroup 6 0x4f765f48a0d27ba4fa452b53dd90be17049ee933726a6061c15085c328cd4f7620784de914f5084453941ca6474cdc9a988a7830e0a842d588a70cbd217e0a38bed0b82051c2e1885ea1c712ec83bc7e90eb93d9e38a86d70c0d3d8623694709b3f15145e6cd9f0e752dae2ed873694a736b436482d3279528261298382914f171c33b873c91471ce49a9867705424f2a42fcc3d182a286c9f28bd08cc711b42358b6a828f217c0728be50b82217c072814727e62aec6158c0d0a8a41dc529414790be03940a390e318620d8c5a38c2b179a49f43248c28828f217c0728abb17ca217c07285c31796285c5a38c2b114e228c0d583c70b82303425b8a090a8a51ac0c38f6114e20d4c92d837305a6198c0a34bcd81ca217c6168a1728c21c141dd8548941315145048a5394e20d4c432864d1851282621483e107d64cdc61881871b3e4d9242fca09143241dc53985c3179a217c5f44a09a0ee170c2e080e514123d9c99193e527d2294a991ca6327ba2f127b3cbb914ae08f4668846916e5282650493231ce5310e2c88e008a930d8c2a49346986b30d47b38c42a7cb12dc9f254718abe4cbc09c8237070551be0a1935ca8c30f84652545d90a60a7a6f2cde52819516e11e944b86e21b7c3035405864a32941f094191f994f2e2f2865ea72b3f3428f9364a72312dc7ff5237828620a283bc35d0782516a83ac46d1c013d861ae8fbf07823e7a642c13927292f3e2c285870a36177a517c05902b103962e085c301c90afe2a283830c2a04e49c840e5857e321432780e48cc303a429c42bf86ba0afc0e1944a81cb03947b045eb8b22292209ec6770b8e4fb2072c35d1fca1984072813d17d248dc37c85eb157904f65178661027a09547cf83b3156a24e42c98718827b19841ae8545027a09541c1813920ea248a09ec661179e0d7412a838302724f2c09e907711a14f2e83b8902827b0c9409e4bcf86ba2f3ca3581871f7e0e0c09c9077128d1986072866117a65174a38466186ba19846208a1b16960c94a37818727964cda9d2c54d277548de9ce8714a1b3156c09c83b306fd04f621483e1027a51aa5ccc517099919861e092368bdb1534378413d830e4cda072c5c30ca603941ae85ed17d22fbc5ef8bb90cc22fac93e813c8bdb194c5cc93a50bda30f45e68b93273a43629d2cb81274a30525cccb99188917b632980e506ba51842f693a517a117b69d284b70cc217b4a02546196c60afc0c3946aa8bf400c3ef545d86ba0efca2dc37d06fe070c7df545382a209741c1543b8b8e0f849b253758cf64e9a933c3df24ce0f6a871c363081e50eca0e93c71f9a3f1c2ba93ba9f970c8c18f876e9ecf19e461c4f618ca632162e080e497a70ffc7e54a318a2e132a15fc2bf07bd28be5b98a0d17722ccc5f58527064a514a2f6c643188117aea1d8c852839051e92d804b06a64c142f68f670dc63d7c0ee85eb023e51ca09ec64317cd03962e180e528b604f452a8a4f14be4364536413d81ca170c5e9945b027a051c38c8a32910b1c24a1b4147828e436438c8a2c828f1c64517413d81ca2f4ca2d8719146103965e985c3078e06ac09e88ab028e2f445cb945f182a30f407284671ece438c2e386a0828f51842c7939d28ae2d8c5c089fb1102221425b83530df21514914837306e23d9c371811f028e08e40ee85eb28e522be71c8a9691572fb426fce39155d04f69ba81ab078e3d8455f8bd1172e311445788ab28be305461e946f06a6119c37e8f670dc612dc26f945d03ba17b42f58045027a51ce0c790270e913d865cc94610b1e4e745b18b81096e3d849f18b950c862e42a30c71915522a6486c8ab4a6eb51845f64bd38b862f4c9ba942128e3061ca37cbd128be30547af8c3ca8db119c41c5375a8da2fb215fd40d004600dc15f847f26e951b65e88b97182a30f425b8467280a190c871542f87f250baa35c5451ebd51a6011803708fd2f4e2e18bd328d2519438d5469a83a5084150818728cd3216385840f06c64f1c6428fc70aea1bc2a33cbb917be2fa49a6c4b726992f4e2e19461083a2e665cc8c1717a6163c7004bd397a6119c5cc47ab8f562522a32c58f28c7164c48840e5957e30dca2f80e51879518620e8bee8f5716445cb43f18f560fc2a2fcc150a8a2fb2a2ec55d17d9516e53b94599492163c52b5457955e163c54c40278122009ca235455a8860f62a29c6cb17d51bd637a86f90dee2b32a28c5f504921852a27c4cd289b145c28c93eca89709541c154498bd219e432f544787b60f740499442a88b024404983dca1c7438c60a544386d20dac01c4fcb87ba0f6c04986e91f954ed67db84cd276a162a7decfbd286d51061ff843ca87f0c1c1644fcb87fe3f2c1ee943d86261ce2a1dc363081e1c2c2a483aea8730f647e386f08297052c3cd8202a86f0ffc39d5435889e132a871cc4117a22e5c25b90e2a4fb17a4342927d1fcd50ce1478614a863082c21f542f8e224d1aa16c645181d3d8633d84b71ec2508c32e82a107c21b741ee81871ebd198625b866105420f641f09422a8570dac37854298cfe1b1aa13c2d30d91509636f8370a84719ec32e86d70e5150861b1840f07b5507e150941d86c6103c1ec527987c249e2a0dd3cb244d506633b86c8a82f19fca0ac3250d91504e22784cea82308f492d8abca81f016408480ae8a93) (ReplayFast.packedGroup 6 0x1bc0fb90deaa5b1404225848caa57047c0e88190a3a712bc26c91d285970b2c16382330cd954a60eb910eaa4f04b49aa5291807e4a42a92c1e102d5548e22284a10aae11caa90c6692631547e085850d09ca02c401284c8aa3b17c4337551b8d3619baa8cceb307163c0aa8bc0fb00f954562fb9234aa2717042ef50b98a12086c85c55118cd2132aa87c23d24dd54361aa83ccaa1705142af55098dda1b941d54883803a220aa83c35907c60e3aa82d3cb046e540e15082e8aa0348d415e940aa5a701149694d5789f6355a1fbc1db07ed4bce0b992f2a73f19a49cf4f9383ee3e4a96fc0f525bd484e0799212904301ac410415f80d2057a898c177226147a60ed91e8a06301a481852bd80d24af2822c61d1bba411413550b98c3a42e48c554ff895a010c03d54fd8f5a1d5c03c800704cd323e0bc8d57094e3e8c40e8017000a323aa7dc08919010cc61a0833101d953e60308fc102a953de380873706324d92a7ac7d10d2d53ce38386b50e7153c6030847ea9df0d841bf523d89aa39ba0a3c7390626051c1ee813303451a96352923ca9db1514a75c1410ab553a621d94e7861a3542a72c409080e03b2a71cdcf19d205d47095379814a4de2a70c05d00c20732a6fc0d701b21af2a6ec0e701d21af2890cee91d1e36248908eb2a9b705b42c394a50b0953660b683aaa9af521ca4b54d5812251d604780d101b651d2a69c6ef249d46ce37386e9026d009e048809301b603748d98026a9a3041405942ad81ea0ab2a67c3e7147153362fa824904e208d2a65c78f0ea518ee31d86f091cb0f9c47254c98a1a14e2a63d457157d47be06b91eea98b07947f154a380c2056295ad4a316b917b62a6845e84bb1c442f6424b84ba092a959d2b319564ad464353e3896e4f8a9c0c2d308513b3e24e85df0b153b2634c866e9d0b1c349c04e7f83d229ec10a4e798122024c1ef484f9d92213c73c4deb812a37aa6bec5df262e35de0fb83da9acf359c7678d7d05ae3a126b3cd6705a60b646bb4d679ace0b5473f49d987d60f9c4ec54c3a90e53062a58e9ca97f0c1c186866ea97b0c1c163466181aa1982a5dce01184d46260249188a973089416654b786ba0dfaa5ac1ef1fc537ae22780389b672b9c2c78afa991337ac6d98c8902f23672a59c34305dd37aea598c9702fe37aaa59c17302ea32caa58c5330da952be18882cea95b196c15754ab88b61322a54c07102624eb2a53c3190d81529628d849ca9335264515524b8dfa492aa51cb1707c62b4a79fc58d0b053bee1ad8e9c9ce339c479f84271df5520e2a781369e4f3c0c79387251e51092e125949129451c3e38794870de12a1e5439482a947053c1bf54a187ce29f2a4fc11d03a6403aa4ec44d2921526e1d581310de129ee06b80d5083d28f651e82a714f5526663182a7162d3c967928f22a92f1c449c054958ce61a7c1635493829e00e2a48c35f06c200e2a43c365290d44fe02e913ea91f0e54378548d81d21272a45c5710aca1bc2a44c0d701b21b02a43c367007152162888538a8c7518c5b952cb80d64b2aa41cadf07de2a4a3d5c7ab17d93c9679287251e015206388854f06ce1bc253cca79188951fe38886ef074d51f65a58b330b1e2c7a56bcf031dd2109c72f490187c624023b6c06d0ed92a2e56b83ef15152a1e1f583e7150d51ee1f383caa8f304a409586f0a8ef03640748214a8eb08540e65473825e161a831c22120c551c61f3936ea8cf149c3655461a0c21e629dfc5c10b860af42f886730cde14649df84c8a35b0fec8d6543d814a0d041755411927e16445c653f3851e0df29f2c23d1bfd2336466858f0b26232a466c9f70b2a23329ced39d16f21654498495b92b616445da53dd8b0e473c2c0529d85b24a729dac6c50e994eae8868586a647035c06a8420a51309c41d550d989aa460a83dc6f50e2941be1de9240a09b103c1174f6193aa0df27adc54d1dae117a50cc46d1431367e83d852e9b27364c74b4c3f84fe0eaa531c3bf087928d61f58ca4943b104c0cb83da943311ac5b6485f88da217a353c4110d4e1ce242fc46b16c11bce33c8a52828f1044a1e83d881cb217c0728147185e1bcc20e8c30914717a432f485f91460d7442f8a7314320d8ca08485f943a217c2f288a306c60d741a88a3514ae1be42e0906f14c52e665cc93b4982f0ce42204ab78e1a1bc42fdc5f90bf5228e451885f0de6107461f48a39146287642f86f3083a2fbc8268a1c9147217c20e88a310be1bcc53ccbef0b26252a451c8a310be1bcc5f78a790a8a1c6486c8ac09147228c2e08c1695530edc9f849d5848e094c01c485f81ca051c42f8c2e914f153494446f3914603944538be50de629c42e08c0d27562502379c0e51856170460685451282164c38a86d70de62754207932293ab1c641ae85c1156e15142ad813907063efc0c3946b0b862aaa453c8a301ca051c61748a3a7ba217c45188a713aa4b040a188d0914f228c9ee885f0b821c246cf88a714e608f49ce8f5a914f17948268a630a8a229c5544d9f9146103c6cf941114e5367e42f93dd1146103c8268aa99c7228d2451d3dd10be228c46885930e35228e9ee885f0b821c245549337030e228c6cf8c10957b41ec2954aa9881e17045548abd273a1c62554c40f06ba170c554859327c92aa67b0871915514f9649c93e51245)) (q (ReplayFast.packedGroup 6 0x200c4094adb8c3a11142848494959b3be48458c9e959318a46a24a8f81da1a948ef85110da92a165428cfd094e3d1a542c49f0946342a3d5c7ab28c651942ca892a95070df47ec805f02a9268649289a1178e53b45dd49f3867e5742415cb57105527a656e8b1307c62b324f1cac916a20f8c58849e193c22a3c1f78ada93c30fac1f38a8293b32b741f583e7150915b62b685630de1242648489db13c60fbc4f9490993b227841f189e8920315cc2bc822c91eb2394480890891cb239447a52b59cbe32ac0be8de8a0b72a1c95a4def951a0fbc56c4d3581f2416a697cd2f05ae0b4c69a4d2f9a5e0b546f748cd919a286a49bc8e3126d57b62bf86f0a49f521c927554d96ae36aa8b0c0fd22c25532af5c4fb094a14c2af4c50b1021121603184849c1303c4704415b80b2056aaf3c06102b5553626a954ca187430c176538581fa12c4298909f00f526a680792bd002e12324b8c3df03de0f624b5c8c11352050c4b548e591ca239a471d38511c625c2af2c6ed0cce4c72540c3e707d62a02af1c1330341528608891c09673155c250890c96030faca504ab395662c041f18b38abc3139c2d89570908717a442155df83fa06d26adc08f0126356a8d7ce371cf203943769256a187007c01790c2886f10cc21b50c3867e097a72bc2a7279536de16b82d51b6d382e665882e9b4f025404990c29a9f46943384cb79cae05e47054c73812602448d74c719a9e369a637cc71196e31bc1698c72996f0b5416b8cb6abbb0ffc41755db854e213a92bc095012619ca865c7e72afd4106a22882e886f024c04883b707ba10da665c0930122495a65ad041219640fa638cc71196a0b64665436d806e00d41b655d9abb20ae4a2a55d98072067ca2355d7812602548ca55d5857a4c44ae9c2ed021202c2ae8c24d05d10d5e2e9915082770d5c09d8372ab9f420c40b55c7ab8e297aae6c10d19b95726ae48078ab97190432b55c9823a40240b355c788da2952ae2c1ab1079570e2199146ab8304740b355bf8fba1ff24a2c945128556f603f90cda19a54b2addc2f504cd56e600c8266ab6f1d7c97355b589de487a41ec0f72a5a135c41e55b384f20a7aad8c1df25e153fe07e94feab5f135c8c155ad828a2672ad4c5db23bd26b64e0814517d925be4d6814312dd569e0b8803304f1548e0269522819f040c06743f186020e2c1f8826aab4b1bf41f78728ab2f17dc33754e9877a4fc29cac3bf21a13ef60f581e51f7943461ff939526ca43447e6543987ae481ca1c5377878648b2868d4e9288125169bb864d12922514ad389029bff17dc354866e928b251432689492b2e4dda4a2c4250c8e2504326894926ee1c1c41d888311b20f149f2827711a237fc47d840f06c6507415e83af21a225126ffc647128219344a48dff046e4f9446887072b4a1ce41f0917fab5245faacbc3b32b2d56ae1f18f572b5310a415093d6ab4f0edcacb55a58c96251c32389410cee1aa436489452a0b0c74a825377a6ee19344a455a388b616dc26853778e0e20ec44195a5128a17dc354866f24224ddc46c8e3911da0d6c378845b23ba3f6402f822528f200e29bbd5972b4a251435485f70cde0a84323894127ca234415e88fb26ee09dc35485f72b460e92ad2c6471282244473d892aab471c1c320857b0e79434638387390e7619dc35986b503ea4344a8255a1880a48b2acfc3ff087543a601190e8ab3b03ec849559b80b202daaccc6a92685565e71c88ecab2b04341075593895a3bcaa6bd4d70071539e28f94e6ab231aa49f6558f8e12177439d4d7783e235daac6c54b2955562e2e185c11789562603380fb05e61dba88fc42705ee447a84cd0992125052e08e81d30295534602894d0ab0f0fbc1ac83ca9d9319ec32f4e1f857a0f741ec86ed02664d543394d498bee3b225abcb571c3e3522ac2c6cf2665179e16c801900121ea43af874b25be090c2f384630c09560e1d991dc8d331a649084b578366352256ecb5715ba0fbc548534f8a124d3a570c2a715c212dc572558181e201f2abfc1d502021dcaabec6b70d76147c39d4e2386260b3a6aed4e50e7535366a681b1035a35726a6cd4d0366388a6d3cda71a4155ee14d84409b4f36c40d78da69a9335640d68d489c3f06c470f5579808201ea95bc79f0f89381e95b818502f2384a648cc91030a05e47034c91992205ec66d5577807a026aabacde7058d55ce28b85bb20f155c628b9078aadf379c7e25099a1320ca2ab6c2f7202555ae3cf8206aad300f403d54358a1a50d2067c2f9019d1ed610e82d30f69559e01b803506da44aa0b1c1d302c541fe0e9956502c741fc0b1556582e6346aab1c21b04cd55863ed8766a3d704348f5555f8202080aaaec05302b1556e0868214aab3489424795578026555600c8ffc93872d344e181fd1295554e252852aaaa3113c518554fa31e0a7aaa6c4f90a59552e28b84c8aa931bbc37485848d3b4dec34e866caa8f100c21c55458cfe351c9b7554384aa54fa6a3c3e11a8d55061d88fd8aa7f0ec48ee4ff7820613f47fb55058bca5414303553d80c637aa99ec2f5267954ee16182b501c954e60f281a0aa6f040c86b501783d2405a852c067214954d63188f748f93040c195852d0ff61f22a99c03f023e06b407c8191299601eaa98c1e125e1483e283920eaa5f13ec90750df8222) (q (ReplayFast.packedGroup 6 0x345418082631a3a595480490beacc73dd468f566180864292b2dcb571a2a596c68681f31a3a0c0487d8d2503ce3444080966118ce129c27d87410c3a34ac87d8d252cb634340f38d11020213ec0f68d0f0112073c5ab8d1500d607cc68e830110221fc40fa8d292cc2319c253852b09a63dfc361876f100603a407386170d7e1c8c2e685a10b4a348c85290790086347ab30cb571a2a01ac87d8d252cb634340f38d11020213ec0f68d0f0112073c0f98d1d0602412482380d51f12015c68f965f893e4682b2ec29d2ac9596e87d8d252cb6344427d8101191e591ab2dd0fb1a4a13ec5ab8d1515ba07940f48c671a1e347407e9084ac0b5814633565987164c92965c5072cb2348287dd64721f634740f481f303de344468692932596595e7d1881ca59743ec68e81f71a5259540f781e91a2203e49658d212cb2343c0448b571a2a01ac0e787572126344cb2b876eacb3142c28195e99a5657a4691565796ae345417a9656a59743ec68e81ef1a1e02240f48d1101f207dc69481f31a1a4a4cb2a8b571a2a073c28392ef25963e8c68c87572126597287dd0fb2c6557a622a931aa1f743ec68681e71a2203e40f68d0f011207d469480e901aa14fc5ab8d15060201ac0e786c30d9a402c69595e90f7d5936363900aa1f703a406a964d2b7243ec695564d96ae34541c583012cb6593468880f925c2401cb2c565d851e344ab2dc78920022d5c68a838b039e4a9499280fb2cb3344cb2bc28f1a3140268049094acab07a40f98d1102f23432b29cde7059d4cfe5ab8d15039e07d40fb81eb1a1a4cfc68e51b9859e13441e391b8a67f4cfc6885651a4ca348ab27c0fb2c8d59360f381e51a1a409468750bf83d207cc0f78d11217e3432b25d5fb1a39591e56e8c66ac8b200c3f155b9ab72349c63d818503ce3442adcd64b2b7234440f381e503d234346878d1d16ae346c68a82992c8a4212adccd1b2b720a1c68a55b9ac9605e4686856f1a4203e40e7806703e6347418281ed1a1e0224824905f208e591cadc8494ac8f1874b23564b8a16592469481f518f55926284850b1a42159c69456478ade3482b22c0fb1a3142fe85f8d0eac87424c68956418502346ab1fc0fd214958f6020961cac770bdc1828d191a56045c28990c0ac73044c875563789f2111c25d563585063462b19cd192c630a6468d562d88ae1272409c3c9032916c669586c509fe040c30b82f101d6204c686806903be565c68a830f0c6e345c6f1880d0d221a5432d87251a4634a42d89298ab2f077c034838b256241243a3905f002a09b2958c00f00224ac27d7c6c502060bc418a83111a2a345c1488d13115a3ebcb0048138932204aa32c08b04424a2a9cec2f106120c2c68a8d1d04420e2c13687871df142ae36290aa8d1734ac06b84ff0a12142c2828d251a4234a469185671a4e565c7db85d31f0a192453c868b273a30f2071cd0d03c234a40ec8d0f0c2e088469396311a3a0c2c68c83191a561c3407580e301ba161c24c962d23be348c32d94651a2608a401c81331f4158c617880d703be0e2c13687ad1f463654b17cf8918cd58b615086ad2b2d558e30b8d2705e2015c0318c671a2631ec07e84b12af21d44810962d1a2e0c3cab18d14ac5b344c30b962d04ea3452b16c21d05f6099ab15c1171a4a13ec27e90b11a4158a627d84fd1a42240469456278862451ab12c1792c4705c4686514385e60b4c84c91432101525e18a80330266588c37894970e1a09e2b11c033062a18d4afd82789eff13f47bf5621830a4252b0fc6c5065547268e48d1aac3b346c13e8d12ac37159c69356198cb20b3a367c01504cd09a625382690c2e1b3c35f406f80de043c076561783aa0bdc4085585a66656143668118a51b44ac94656159a360e6c68656138ad6349a905c21b05ea13ec036810301b2147c28c8d291a4602349058d1103ae4124823952d093e4c1c68f520b811a13ec03696032a5a1f948239001209209940f081dd070e34349058d0eac23580c68c8103008201f43a887dd193e34ac28c952d1a45583e1698d16ac1b04343dc8c672c060104b0450df8a0e437c694560b95b618743f2900123b5582607e807cac0f3464b02c2971a35580e253849f18ce445468f560185a60caaaffc39b1a3557f62848492ab47145cad155fb872e346a961c08b258557e668b95f7a506343aafac56b1a190a46af78290abe71874284904720be123caf8c019231557be0818303094e4d3aa1ac4e1286951961698814a1bf140427d8d231a4a025486f546389c2347a8efc5bb1f6d3ff617a806b1ffa1dc47fa8219044220341688d170d224a047e2865907a25032148cc670522346a3fcc80d0ff142ee68690b18af634a2845cd0d18f642ea7b6c1931a35351613e8d1a993f346417c8103094e4d3c5ddcd1516af0a1c68d4b5183e605c42b580211a4e12942548d251eda319a589c3190e6a5794a534193839e2d4468890ff006a046c097812d1626343c68c81dd03b634a468e8fbb0ad610cc8928d211a4e451c06b80d9021a1ee499184a51a56106463386c50e46174c1e382110356170c2648d232a5a1f7c3f290470f1e20343fa81930d2612dc8584b5183a248046874b13a402343c0e881db1a22347408991249623462c6904add853a346a409c30509fe12742bd86171a521c940f1869526ae) (ReplayFast.packedGroup 6 0xfdc2d28d290a3614446908d250c3a112c348848f0a4e12ea1fbc4f7006a008425f84bd088e134c2408d1e871b13dc08d80330a3a147c28c8d211a52348c2d2903f08964a1a1c4c6271a2a01ac0968d0f011204bc16f811b00660f840ed9091262a1f14813838909ee147428f85190ee634846948d230fde169481f844b07924ca425f43898f8a409c8489315025a343c1f086271a2a04c409780330712185c8fb8d2107ee0e3468b43f783b60b7c08d803504420f2496188ad032a14043d485a11a46413c268865905650e3696c8667280d0e26016802902c603b43e2902721224c540968d0f03b60f843138d15026204bc08d803500665814b1a83891a46586496c8f991a2e16844094389806a4244b1a9315025a343c0ed86271a2a04bc098802d0052058c07696050f8a1f3481383e1023600cc83192d90d82345c391872f07920fdc3788195071a0e242d3506380d619642be86f10cce418ab1ad091262a04b4687808905be076c3138d1500d600d40978131005a00a40b180ed2c0a1dcc3f787c5204e0f8408d80331a5258d469185a5207e0f2468b92d90cce196437884bf089615fc69056359a1e3704b0cc06b0cb219a4831d0631a2d5816b028d290a0e140c6908d232c7657b2b02c57b1a4213ec69296050a02348ab02d6350a6a25a42be86f08f8b424498a812d1a1e076c3138d1500d60224098812f05be00d43b796191a521f1427d857b1a411f1601a812f026242440968d0f03b6022416f86271a2a01ac98a876f005a00a40b184f701da586469487c50f5a0f840198d250f7243846888d19084e0cb436196051a42140469196350c2e22b468b866925b158d635d86bf0cca1cbc37856198a0e3484b02d1f722694c56014802d02c603bc80480ed0a263492848c12d1a1e189c68a8029005a058c695931501de40240768d250a1e14442868d211a52348c2d29090a653196496c8d16a1233774b229090a62b34ac0968d0f03b6189c68a806b01120b7c98a92ed0ede412440190472652348430e9555aaaa1252994c12d1a1e076c01a857b1a521c949ab91e11a494c5638686171a5604b468781db07c2189c68a8131025e0b7c01986f10bee4b6468b92c325db04bc096850b0a1234a47dd8d20a5b30f6c1674627abfe189a31fc283193d18de31b863f0de14a1e25f8635878e5862313c131025e00cc13c870d0c4e1bc216fc2f10c6a34ac01982df250e18b413c528785be590468c82f72c9541fe0198c7d0cca520231ac63505bd18ee1ea8d0e8c6b0be4b1a434ba07e348a1a0c4a72c8d0cce1a586ba85f718d431d42df817e0bc408d8035004200a4016803302c63454181830105ea0bec6958d1d1a32345c16f8d5501da01bc6888c6706820f1ca2183d51a1e41fc16493290666344c94386bb1a522b2409885531a1a13440bc8d232126532c81f507f9a2a0bec68b83011a3a0d041ea8035005a00a40109443060634ac019866720fe34a42a793830afa04da83fcd1505f6345c1818d2b0cd2348c1808d1d06820f5468783c7019a032408d85a5207e4b643cb43419a2a0bd468c8163005a0bc416f83011a3a00a407682fb1a2e0c0c6958033059e3f1433383412902106216fcd1505f6345c17a8d19060234741818d2b017e0bc408d803302c60b7c9768423202e107c167838706ce344421284310cce526c1d1907f1a194bb61818d2b0a32348c28e8d210896147c694802905f6345c17a8d190602347406680c7018a046c01a8021005a0f1ca2183d51a1e169481f87910f2e1fbc25f86592652344c10d87450082581216fc3031a561464691851d1a42112c28f8d2905f6345c17a8d190602347406380c505e2046c01986af05920b3c16f83c707aa344c687821b207e1e443a280412c8d0a0617884fd02c64c541cc90691a1e046c097854f0ade15c469086f1094e0a0469185a52a5a1f7c3f1878f100640fc2e883c70e46108a140d069006a4bb468c963b1a560c0c1408d14ac771464b03c6651b814bb617c82f31a564bb468b55b98192078c0c983991a393dfe0eb8f7e8f9713fc28485051a4a34846918095103d0fd63918d1103a60e1c07780d11a32058c03b81790232346c1cb8d1d2c76109c1fa87cb0eaa09f4b2154ad89fe0c14824533f8a56134c2c493398b421722836c30d20d94af607c818500f543ee17f94aca17f4af42464263a0023b2a0b1d64702c643ec69290092cb634845ab8d1501d212c42568d271a3e3dd42b386170c5615bc6948d2b1a1a4b2cadc83032b2e53ec68e81ef1a1d058e87d8d252012098c27e8d2902c64cfc6334163a1f6349413184fd1a52596c690961b16ae345487d8d2504c613f469481f71a3a07d4686838b03d634440f89293201205ecb2a816284c742fc63390fb1a4a4024131933916ae34540e780d519ba344c64c9606acc300947c45655884e581a99cd0fb1a4a40245ab8d150112031468781ed03de3434acb8d1ca17f42fc68890fb1a4a40245ab8d152caa0224001800f1a1e07b40f78d0d1a3a05e499c91feacab42fc68890fb1a4a40241318b571a2a073c3b4830105ea3474b2a90950eae1e7c2148206a17f43ec692900904c62d5c68a81cf15ba07940f48c671a1e347404483010ed1402607e964684c7591c30b965b1a42073c0748263093a49942268d231a3e0234b30426396ae))))) (q (q (q (ReplayFast.packedGroup 6 0x34a40f0816b1f4618dc0bc8d110f724b8a31bd64f0c2e04c468682df29fa345431b863d026634ac687850b29f51e1e1368d192c9e00d424e86170a9e3e9c09882df0b0a31ec3c386979f4653f4199c6311a2909b60038d25006a1274014802d02c61a5c08b881f20da43143454007806a127430b813105be40244018d290ace349c56e8c6710261e1c63d84b11a321e247d1833320021d5c68a807b000e09b2409c8031a52159c69381310f0e3e8c63d84b10eae1f12401d009006a127430b854f0262343416f811b03c213f43a380892562343c68a81330c6d1f16b279094866700b40b186970612430440f87cb066634923dac7b500f91f06a8b87b5800e09923c3c1311a1a046c2b38c7b02cd1a5e0988d0d023600d434b830906160c1c68a8d1d1a2e127430b8ea70ed31e1c76546978262343416f811b006a00a4016816301da01bc077811318ce34440bc81d3206202246878635826604d47d04627ac823452199c4f91a56348c31e907f06650e3628d85151a521694691438984f20e1c77c42758f22417c110819387160992098c193026234ac1898d1701ae0c3468c83191a3a346c0968d0f0792593c0b182931a261ed42128427042a3442098c1930262346418383091a2e345413a87a90712185c456438984ea1ea40c981311a320c2468a83071a2e0884588819301d600d424e4275825a343c0c981311a320c2c68e83071a2e0f241848d1504420e3407582df023600d4827878f0566065432c865b0b4213446914131871234840988d15032603ac01a827509390e260988d1515ba319c033812d1a1e064c18a8d1d061e345c1e4964f01ae046c0b18509203606ac1c48425084e08346884389ac9e1ed4b0e4131ac9e0e24694850b071a01ac0968d0f01120b7c82490470ee240040988d210c3a123e247918a8263064c0758131025e00d47d043f78ed2429430b80432cc50e26976964f2c8e0e34035812d1a1e022416f90490af634841c495f2871b064c06b812d1a1e0b7c014802d017a07740ed8d291a3a46a456e83151a56319c68a857b1a424d3c1c4c4a92c25064e0968d0f0c6a34840c981dd2161064e016802902c6064c07683f71a221ee41c68d2b2c72346436284ff01de0e2468e86271a2a04b468780890f8a3ff21fbc38d1a564bb40968d0f03a21f141fb8d23071a34ac016802902c6064c07680ef0c4e3454035808905be046c01a80330ede1dc4813880d0f824b0c34b8d170cb246e23e2c6351a42064c01a919a8f8304b468781d1032618d469080350e46466c3138d1500d604b4687808905be00b40148163032603b4077876f204e18d469083f71a460e2468e8131025e046c01a903325860e1c68b8423078e06542d084d10cd657b231ac38d1a5600b40148163032603b407786271a2a04b4687808905be187428487c11a2207449129554891f006424a43f7871a34ac016802902c6064c07680ef071234743138d1500d604b4687808905be046c0198505091e1c8c1fb8d210c3a1f0468881d10ede1dc43e292c3204e20346948d17207e18d434b47c181de2b743dc85a7ac064d3c63343f7891e1c8c1c68d2b0a0a00b40148163032603b407786271a2a01ac0968d0f011204bc16f8fbb1a5207741fb448f871a34ac282802d0052058c0c980ed01de0e2468e86271a2a01ac0968d0f011204bc16f811b091e34840b68fbb084634a41e381dd203a40fa247c38d1a56189c68a861d0b4d0e360b183891a3a04b4098812f091e200c1c686f102da57921c6c48f0326204c35f86c302c604b4097813107123474401838d1a4600b401480ed01de343c16f811b0746108c21083c7084a0ce468c832d0f821e3c81f857d1a51204e0b1812d025e04c41c48d1d10060e34691848f0c2e47dc2d38d20871b1994334838d0de1200e247819307123474098812f1592529a2d3c02d0052058c0c980ed01de0e2468e86271a2a04b468782df023614042d38d290f8a07446888add0f72580c3a08c668f8b02248199559070e2d422d3c06b01120774819876f070e409c21183c7207d123e016802902c6064c07680ef071234743138d1500d604b46878089026204bc16f80350e461cc439a86f11a520774b038d230a060fde2d2876f100617421c6c73107464c720c9c6271a2a0e340c98d17044213dc1c48d1d00d604b4687808902620b7c08d81630b4e348428d85150a3a34a42de8d231a5607742d2865b0ee21dcc24790f522d240043f78ff907ee49347028a688b4f169c69286271a2a0e340c98d1709ee01ac0968d0f01120b7c3e28d2b0a3e14646948d2303ba0d0486947cda08e54b23e2c22109ee04b468782df0042462c30e87b125861f9c0ee87c51a52112c28b8d228b4f0e340c98d1709ee03641c48d1d0c4e34540968d0f05be00b428791130a2234846958d290c3a0774961438d95ba319c07d9632832713dc1c48d1d05be0e3468d839903250e3627b86271a2a01ac0968d0f01120b7c010876f0ee241243b990272002411c3f7838d1a56169c28a850d1a42349430e95f10f8b036440c962e8b4f04b4687808905be13dc3138d1500d61dbc81387730fde0e346959049208e036408d80210066348c24782cf078e40fc694851b0a223484692861d215a58ba247cd231a5613dc04482df00d61dcc3f79049208e1dc44068659248e) (ReplayFast.packedGroup 6 0x5e41368d2900de343c0038d210262343416f811b201e1db404684a31a46347c2dd8f6a84eb00a4016816301de402407685111a4909b65dd826d1a2209d468c80071a421744695861d0262343416f8d1b0c6a03e414b463583c20592136c2751a32001c69085d11a56187434b81311a1a058c31c863504da0e1c1c591c91a391a5e0988d0d02360c1c1858d171a3a0e2c3b495248c73174469582751a3201bc68781311a1a046c1e381990c720c2c68e838b207643dca92463984ea346408980071a421744695861d026234340b1863504da0e2c68e8d1b0862083231ac0071a421744695861d026234340f082df02c9174613a8d19026234340f0806f1a1e0b7c08d8163061a4c5419987470ba20e1c1c58d111a3a10d4089841903320832199c06f1a1e00d4019808b011a345c1998d228ba309d468c830d262a04c468681e105be046c80781792aca0a5e14b8c6684eb09d4b23448f8cd2388a1a5c61d02c909d6b2781311a1a07840038d2100de343c16f80350066059430e8d2b04ea022c0468d171a460c4c199c5190cd20b3c0cf84d084eb04c468682df03c2346c0378d0f0266046c807874702f231ec1c3838b1a221c7c68e8433220905969129557092901be0038d210262343403482df011207645ab8d1500de34640b2964f0c2e09d469485070ee61f9caaa4275891e3474016806f1a3209d401481632c9e0d2c07683331a562d5c68a8131030e001c6908d0d006a008439a85d10a0213ec86f8d231a4a1ee46338d1110361b341c395210c6917461998d2b091e347439a802d00de346413a802902c604c40c38035004217441c384232886520a2e8c08916ae34540988d0d03b201bc68c964f02ca185c16f9032891f01bc2478d1880df0ccc69581311a1a02240038d2105be00a40168163061a4c541a580ed00de044c08b8c671a2234940bc84fb19010d2e1998d2b026234340ec8089000e348403482df09ee146428987731a4634943f3834a82cb0ccc69581311a1a076404480071a4201a416f8d192c9e18e43b987e702ca14642898d231a4a0d2e22583410919059668c964f026234340ec82df011201a431c8773101e2d5c68a8165071634741c38275066634ac0c391b3006a0084014802d02c61a5c694834b0c6a04c468681d90e46173a1a5c1311a1a058c0c391b3066634ac68c827502ca0e1c5ab8d150716347434b8d29005a00a4076964f03b20b7c04480690c721dcc407876b0f1e046c01a834b0e4617442d085a51a4619a4268434b82c652242118669078e0d2a34bc02d005200d401080330e6a2c4c9c184228c7304c46868b571a2a05941c58d1d070e346413a83331a56061c0038d21006a0084014802d02c613dc283850101da34a46918735216619a431ac42328864c720b2cd1904ea2d5c68a80071a4204c46868029005a058c2478d1d02ca13dc27d90df01da1ee4633881b1a21059668c964f02c9123e13a964f16ae34540988d0d210a001c69081311a1a00a4016816309ee13ec0768d2502221ee463392e11a2109d6b2783331a562d5c68a81311a1a07640038d2105be046c01a816301d60c641898d1d1a2e0e2c1e4827502ca065428385010b4234a469184d10d6241aa199cb571a2a04c468681d9000e348416f861d0a120ccc2478d192c9e18d41c588131a39123e19980071a422d5c68a861d02623434183939d1a2d0cce0038d2116ae345430e81311a1a046c014802d02c60ccc24780ef2012593c13680ed1a4a34641c585110a1a347468d8d291a4610c48b38cb4891f001c690850916ae345430e81311a1a0764044806905be1dc43b990010fce123a31ac0071a4214240988d0d03b20b7c0448b571a2a18748194333800e34842848b571a2a18740988d0d03b2022416f8387206609b60038d210262343408d8029005a058c077900901da3494288850d1a52485469141658262343404481d902360b7c3a3400784da0ccc0988d0d006a001c0f081d91a52343c28d8634800f00d40168029004204c468680070716347416f826d0c2e0594409838702c6346c31c8d1908621064a21881f1a4a40249618d172506520a31cc1311a1a001c68d838b1a3a2b74633826d0c2e0b7c08d964f0c7210cc6888179229253f231cc26d112a18cc31c82df02ca185c0988d0d000e0e2c68e8813070e00d40108029005a00cc0b18696912b0b7cb27816504da185c9618d1702623434003838b1a3a204c1c38d2b14d23ff444a8089084a57da534c26d0c5e18946958035004200a401680330d861b146929383059e14dc2719210912b593c7fe832d002222543e1481386160c4468c8d172c9e4b0a0b2d64704da001c1c381311a1a00d40108029005a00cc0b1816518f605e4b248d1b1a2234ac63e86390c6634541c58d1d063210cc34bd3830831059606080cb04da185c0988d0d05be046c34b81649007347494d8d168f0f04c46868029005a058c8d581171a3a43041c58d1484db00d4136849c8c6f1b0c36291911a5509b600383870262343416f811b004200cc07580d909ee146c28a850f04f234a46918d251a2a078404690090716347468d900f1f12449463381791a21001e0988d0d05be046c00384f70a3614542878d291a4634940f0808d20121d1a003d64704da34640038d25006a153c24e81311a1a046c0b187870ace)) (q (ReplayFast.packedGroup 6 0x18de270853a8737129cb044397ac4a3442121c21b0082582412187a50eb10e2617c90488683159c690430f89f6127c8a942919a4234541488d13061e34acaf7964685230bd4036900909ee0a4469585190a3e348c694808d08960d0480f800702c607846868add18ce54b43f287e720021d6c31b87b4861f0bd418e85191a46147c6948341011a402427b920b18ce0104b0890a502d3075c6884073ac82159c69384b10a3601cc03381631a3215ec4808d0d18f61f143a887550f020c3c1c48d0f012205a4076430fa0120c5418783171a3a345c69581df011652b2111c1792c2905a63a3858d000e058c68c8d1b02d231ec1cd817082d309f468987590f8e1d448308007072e34740b48d0d073643b411181d51a2105a63a89061072e347413e8d130eb21f1c3c081df04460e1c0b4422381de035c11182791eaa58a468b87b9266a34421cbc0d704fa344c0778163072e09e47aa82192286345a3a3d61d0e5f010434bc0ef00f918fe2c6800718f641a468d463985ea593c00381630eaa417c84a87c118f618de1c381708c6b1134b2785310d8a4c6c69545d19a3e010c258863722c259422d3cd0d03be422a1c9c4a9095e34847bb8d1e8667499433642fb8be21852136c5230cee144c36696311a32593c68d82df1a220a5c06b811118ce019c1438d1505ea0a4c68983331a4e061413682fb212a1aec3a887590cb241843e392852c9a345c68e95852322348c0668d28866704446338d1301ae0b7c68886cd0a261c7c19983f5072634821fac62b1eea4c6c32b84590c290e4e38f82f52c9e001c0b183930c2e1aec32b85f107ea34340bc902b2126003c89b43f582e215942b8948e8727086c17a964f000e058c13390210ea2424c0bc96251a1a0e6468e81d502c90cce9658d2900de57d217dc62b1a42185c14b811118ce58c468c85131a360b7c1438d1505ea3444b2786770a4606141369095267a1d443ac92cb20421f1c17d8d2904d610942138387228e3472184cd6f1a1d0bee363832c85bf045414bc6cd04eb144c29f426d895e12a468f8d210c563dd2131c44d2635088e0338f550446345c689808b05fa010481441319fc6343a066c1d71b3101be6888c6702f2030406580cd026201cc0378d151a32346c1318d1d2c4e0e1c3d742638182032c03992a51a2904c609a816302620c348704135800e00bc00f8031012a348c2808d210c5645aa037c06f02c601cc03a8d151a42206c9708501070e34746918735262e108c9498d0f078e04d2098cd1118ce346403784f702c603b40988d1504c6347413a83f504d90a1631686be84db0e1c688842718ce01bc06584f702c6177c13687110b42152c9498d0f211a08b43c187890f1e1f3c0ca911d078e345c167866729820e4c68d42759a3a109c6338179018203346a28d130c5a42647aa960e84db13dc98b8d230a02348431e856704da1afa131cd1118ce04c468a84f70e6a098c98b8d230a02348431e856722e209b669386550f55098e0b1873500de4a4c6878135078e57ec211413180de058c40d92e1070e347439a8423078e04c494981351a1d066e30b94fc826b032c99885a1261e2072098c5b3266101be18b83191a2a4b8468e4007806a001c690806f1a1e04cc09a813109ee142428385011a5634a469185bb09a21994378872f262d04c60378d0f0262343416f811b005200b40b1826d1a52098c1428d2b0666147c076819b1a4a1ee487781111a223464633817925ed066e131826d1a520a14695833304ea001c69081311a1a0b7c08d819b1a22074c647900f2cba319a0cdc263050a34ac199826d1a5209d40cd8d15000e34840988d0d00d20b7c014802d15ba539cb018c671a3242f414b87e50fce40043ad87c102c2425214bc0071a42580c1428d2b04da34a428f806f1a1e00d4a96848d1a4611142dd84c909ce347a142c26304da34a4014806f1a1e0a1468c90ef1a4a001c690819b1a2a187413a81311a1a0b7c0b281d31a222b742d34285800e34840cd8d150c3a09b4694826304ea04c468682df005200b40b281d31a222b7490b8c672bde3492131c19b1a2a001c69081311a1a0b7c1428263052e34ac30e95971a3a0c2c1888d191a2e3ebc4568d250f621f9c6ee8adb1a463dac68f426381d6066c68a826d1a52001c69081311a1a046c05e90092c9e349468c8787061a0c1c0b58d2b1a2e1e2430e8262852f066c68a81311a1a0b7c08d83190626347468b81df0716433a142c19b1a2a09b4694806f1a1e04c468682df023616ec691808d050a0a5c69583191a3a077c85b4297850a01bc687826d1a5216ec69185a1033634540038d210262343416f861d2b2e378468e865b0622345a142c0eb04da34a40988d0d023602f4804964f1a4a34643c3830d060e05ac6958d170f061fac17d419b852e0c3c68b808b05be0c2468c964f0262343403483151a3a077c82490350236066c688900f103a55941428c6685f701bc68780071a4216842dd909d1a45066e56e8c67052e0c2418a83171a56035c1368d2900de343c0038d211ef2327c0cd8d25240a3dc214bc26d1a5201bc6878135026604c468682df023600cc13a82971a560bec1998279070e1d1c0ef94971a390a5e14b828918ce001c31f8d20852f09b4694827502623434014802d02c6349490b85111a2203b40e9811118ce) (q (ReplayFast.packedGroup 6 0x4d468a80cf01de034c0688007070e1c440b28d290aea15ac69384a90e5e01f46898043068208a49468d1e82cb0bd456e8c67019e141c09881d71a221ee4b01839b0f8200248f387b08263033c0778add18ce019c0b284bf1a4a129c0984135800e058caff8170826342f4001839a81c7141c3ee80cf01de2b7463380670926125425380130f7205a440840cf84d6348409a80cf01c6146c3a38d2881c704c4692826b1a4201d456e8c672c662d5c68a964f02c60a4468e929b1a2e0cb430b88ad20421d44071856f1a4e18fc8bd40e395ba319c5ab8d15026234940b1826b1a4201d41488d1d2536345c1968617115a40843a8826d1a3e033c68681d903c2343c69480910ae6159c076956301c50cb61488d1d019e04c4692826b1a422b746339633065a34340f08d290ace349c7ba85d0865b04c4692813504d634845ab8d152c66593c56e8c670ade349c25892650c72348c3fa852b0c6a32a2148c0cf04d60d2c69040cf8262349409a826b1a4201d4b198b571a2a0bd456e8c672c9e001c0b180cf1a2e0a4468f8043095a09b48528751011a00448108d2304ca14541c3929b0c6e3472148c0cf1a2e024c0988d25026a09ac69080752c662d5c68a82f515ba319cb27806702c611341489049011a348c28a929b01da347418985b104d634840468d230a2a3dd2148c0cf1a2e024c0988d2504d6348403a963302c60a4424e929b01da347418985b08523417c56e8c6700ce58ccb27813516ae345417a826b1a421454691808d0ed61e3c28d8d291b321efc0988d250a3a34ac362832d084a03ac0678d1702c60a4468e83950e46108491f8387078e0f541328d0f002a0e340ca4395ac662d5c68a82f52c9e2b746338067026a09ac69085151a4602343b9880f0262349428d93571a510a46b198b571a2a0bd4b278add18ce019c1358d210a2a348c28d8d291b321efc0988d250a3a34ac362832d084a402ca3b8d10819f04c4692813504d63484b198b571a2a0bd456e8c672c9e019c0b1808b04424b0c6f190490c2e1eec406875504da347c2269265226a12746918d2b01d6196c36280cf05661a4c21283e722d23472136c043095a5822098c26d04d63484287807515ba319cb198b571a2a593c0b183f7072a4a6c68b81310c2e3ddc68f804305221fb43aa905f00f205847fc429184d6348428781310c2e127422182911a4634ac0b1807507ee0e5494d8d170cb604d425d868b89a64602098c2911a4634ac1358d210a1e058c03a83f7072a4a6c68b865b16ae345411081352c660bd400388ad0f521ec482787eb0fa20acc34883c70d8614ec26984bd0b42062c09843f78522348c046826b1a42143c09a80752c662d5c68a82f52c9e058c1fb92c30d16200a1fbd63316ae345417a964f0522348c0468add18ce019c09a87730fde34ac91187bf04d6348428783f702c6185c7bb849d0726347c2218d27008615bc8148d0d02f21db4688468b826a58cc5ab8d1505ea593c003816320660e1c31bc38b2c450e5668e834b83be078c85d429184d634849328617052234741358d21026a58ccb278b571a2a0bd4acb8d0d0aee11542878fa10683001c0b18171072a346a148c26b1a42143c09a807515ba319cb198b571a2a593c0b1929b1a2e499430b8787115a519468f902100861d44a8b84af1a4e15bc2b38d0d03c234a209ac26b1a420a4469281350c6e34ac282965085230d2c694963316ae345417a964f15ba319c14883410b4e34741358d2100ea13fc27c8d2b1a4602548d4463782c609ac6908075026a34ac2828d23206e13dcb198b571a2a0bd4b278add18ce0a441a085a71a3a4a6c3454135869634a4b198b571a2a0bd4b278add18ce0a441a085a71a3a09ac6908075026a46a21a5d63316ae345417a964f15ba319c14883410b4e34741358d2100ea058c27e850b0a0634946958d23063240da1a0c4f704d6348403a81632c9234ac1a08d2909fa140c6928d23206e4994351853e868309ac1a0429184d634842bd92cb1a5109ae3da800702c609ac1c39623069609ac3d28d1d02c6074c688915b1a3505861c3800702c60584b11426b8522349456e8c672c66593c5ab8d1505ea12fc1368d2b0e82128c68f826b0f621f448228d230a1a50d431b8659238d12fe30e84be8f6b14042838d231a520a44692851115ba319c3da84a328c614e23dac2911a4a58cc5ab8d1505ea2b74633964f269e12fe1368d2a869758cc5ab8d1505ea593c25f8d2b0a120d2a25fc29104da3492148c4892c662d5c68a82f515ba319cb2781632bde0a4425384fb1a5612fc68b8093062603b40388d0d102620943e244bf96ae345456e8c672c660bd427d964f094e1d0430b95ef1a56122414882210f6a347418c87e5102634348eb8091012a343c69181dd089634a439a856b294e18e432c87b70fda0acc0c584be9027001c0b181d903c2074c6878d291a2206fc2d9c5b303451f965ab8d15011613ec56e8c67094e58cc17a964f0f8b019c85e47b596ae3454110808b09f62b7463384a72c660bd4b278067217a13ec56e8c67094e58cc5ab8d1505ea1e9413287b120421d44a8b800923cd1e960ef8d0d2c662d5c68a82f5070e3db23c3c6371a9250d23b6c2f920b2109419686c30cf214dc26984ba8e8f1d1c68d432b85a20caa3b4c2f32c011d1eadc81e11a19) (ReplayFast.packedGroup 6 0xa841e54395849a560a1c9c35b2a7e0ec4839843a871b0e340a0814312d90e364d5813f14b90e2628684e509990d2e04a85171a810d067088dcd02ea339a196d4d324a10c260f295948523538c1488d9b0306324a148c17d02ee321a145c34308750a0654284ad1a0509f60f2820e84d7021c17982d51fe909a608b8f848447381c95a419b86c2053c92a4193857a19ca0b4c4c30ce505960fe83251ca2395432d8e4a82c70df41c2812900b2072c0aa416189fa078c40841358632354a098c0ff0711038e47288f507d60fbc47b40d3861a1b441a740cf82024762039c44718fd01be35b86bf0a3219ca008c7ab1b9d001e5dd8d1b000e0bd414c8d18800f038c06780ef15ba319c00380d31a4204c400887b909fa13fc0398d291a5634542b385a71a36570c68e4011800e2b7409a80cf023201bc6918d1101a634840718d0d18ce004468a81610ea21e0481092650c2e1b3c40e406f81c6343456e85050a0601ba0b0cd11002234540718d0d15ba319c0bc8135019e0464098800701a63484077807902ca001468f8f770c2e595ca7e4011ac3a038c6868add18ce05e409a8d190262033c07780d702c6424c3a8875920c21f1c0b08d17266a004468e41618262001c0698d210c623d5209ac131000e032c0718d0d019e03bc06b8add18ce058c08b81130f9634946888d2b09fa01cc0bc8d291a2a346cb1392a51a3904c600383870262345409a84fd1a52034c69080cb01c6343406780ef15ba319c3d7856718f504d60718d0d019e2b746338d250f72045c688881b1a3104c61c380cb01c6343406780ef15ba319c6a28d1300e61ee46888179251e424a039c0d31a422b7463384fd09fe34a4695863d00e5034e0718d0d019e2b7427d85090a0e34943dc806f9a5601bc6944007800e2eea008c21d2285001e06980e31a1a033c07780d715ba319c00381630326344c10d81690ea21d5c83090210f3e09941c38d1b002204c468c91431a2e04d421284331a22074c69a902b03560224184413595ba319c0b181931a26086c06780ef01ae034c0b48751204209941c3801120c204c468c91431a2e099c0718d0d026a4a0c41081d91a1d00460718d0d0326344c10d81690ea240841328d1b01a6033c0778add18ce019c0bc81611a222044219801082d3064c689821b15ba319c02080d301c6343406780ef01b201e403e8c7b02f2346c68887b9022609b41cd8d191a3e34840b4844d1eea158c30b8fa12516149495841938526346a008c08b0112004468b8d0f25f609920b4c0cf01c634340e98d110f7207846948add18ce12c4b0d413581c6343406780ef15ba319c04580890186345c68792fb0f5d04c606980e31a1a033c0778add18ce044c68881d30f5e346c1c384310262022c04495f88263038c68680cf022634440e980ef15ba319c03392c881a7033c0778add18ce019c0718d0d1a3a077c069904920be40d40988d150716064c00a8ea682632b74633963d0262038c6868d1d03be2b746338067019e03bc06988110ea2059468f800702c640a4b128d111a3609f409a8d1282cb2b74633804302d1034e0988d1d01c6343406780d3000e022c04680030022345c69181651a260894a9e8d1f02d21d4481081931a8a34520b4c0cf01de2b74633800702c609b403c87b9072d059600780e31a1a34745ab8d1507164c943d68fa31d4d04c60988bba826b033c06c960d2a6a3482098c0cf01c634341308d1d01de001c0b18711210a0ebc6878363034217047f140e3819e03bc56e8c6700ce001c0b180e3022e044c6928d1102621f740cd81352c4a06141118d1b1a4e34541cc856f1a3a34840ea8301094e4d0209ac19b0262408406780e3022e349407780d901ae2b746338165070e1c4409a8d15068e0cf47fc81691a2e0d8c1358303060234ac68e8fc7081e1bc413485771a4109ae09a8d15026240840b283871ff2345c06780e3068e05a4388819b022634440778add18ce019c80382651a2600441458811268e074431d419b819e58ac0714169826a3454098902102ca0e1c7fc8d17100e033c07180ef15ba319c69c8d13200e4c94b1580c9060634746958a7b0e6a1c8c2e78d2882cb058c00381708263038c3138751019e038c0898d11022e34940778add18ce0594693856f0ad6348469484fb03ae04c41808d1b050234720b2c4b12c41038e56e8c671a32038c690856f0aee15fc2bd8d271a5205943a887f102d2349427e84b104da18d468f4169819e03bc06980d115ba319c00381151a22061484a909300f20e4c689803b09323f520b2c0e31a4215bc6938d19026a345417a8add18ce033c0778169096234943dc81651a220e4c3cf8185033505a60718d210af634a42b78add18ce346409a8d15019e03bc31c879d0fea059469284fd0a5614c431a8ca90d8a57a20b2c80701c634842bd8d290ade349c68c81351a2a0bd456e8c67019e03bc03381151a2206140eb80cd040e348c68d8425084e34741cc93230e46173c2e5850b0b4234ac93286a91f6d038e68c81351a2a0bd40b287510fba40840718169097e099c00c849082d305943a887dd01c6346409a8d1505ea2b740679021000e349408c84fb091a0064132838721fd038e0b287511a3204d468a82f515ba319c25384a91a4a349c25f856b01c634a20b2c00702c605c456e8c671a32)))) (q (q (ReplayFast.packedGroup 6 0x419c1a0477b85aa03d46e680451c22047404d87610ef20524ae683408d73007402d86b9015d1dde6e68e111cba0074a5b836f070a0dfc37786e90eee361c02d86b9049a02ba3bbc1d302e6047402281b301e6052480287770ef21d8404d82d11e3a10a23bbc1d5023a05248028775084e1e0477391ff04f63ac239fc1cd0b8252d235cc01d020e39746e6810519ce05fc01f81091dce03bca5b836f0d7238449048e43023e06b40e88149200a1dec21284270eae3c0482987871d611ae608381051cba373489c8ce6834f16fc0d3407f807e03e40bf8078803b0e1414a837f06c20e140d594b71b9a0dbc6738067007e1ddc7088341023a05243ba877b0eae01e403f86b9017203c400e8ee71b0e34e413d808f1da23ac439f89d48eef3f64900837f06c23f646e68ef91fb252dc70e80711b9a390c08f8089007e019c1bf8361070a089c0d5836f02921dd43bb80f101f6361c773805b04f634e401c8eb11da21cfe221873e8eef37341b7803f0356390c08f877702913c7608e80f5008a05243ba87790f021d8404d82d51da23d8cab78eb123fe3c0277cc17f02e2079c72e4ecb81160bcc8244c1b822e14fa181cf291d1e3c8478a83031d65306660d8c188fa3320c863952c876338bc20283b10fa13a9e1d98fd89d37146483c42358bfe08d272fc653181917ae46c85eb14ad39562358d729ca312742c54a6183e206924d7c709089a31a424e493796022bca472c70911ca1cea471c8e3126e26bc09f8a609c9705b409b4e07a94a4aea62ec18918b925d606e948712e92636031913c92e70fbc4b94245848a093c01c497d81fe0ca495b820687df25f41f7898c92eb1c44811924e87df0fbc4ba4a5f831204fc0da496f8c4a3dd2470c54526e1231e463896f028204fc52f48c7926a231c0a288e09c0b0f8c8bc497d87ce0f8c4be4dfb827e4d6ca75482d86aa20b22c9c593177137b6141822b05cd278e18082fd1d3d27864f089e29bc71a6c1ab4de18dd21bbcb294c698bb631a20d3c133034d377607480eb01be510ca4384188b6707442d947e583a21f923b9c1250ee5373e22e963a9b33074c8464d7d820257aa6a9d5dd2081351666593949a83022cac44d3589fe54da156c1db0559320e2808c829a671354b1b45e7822e179a697c4fb2cbd1e1e1d0878681a7045c0694d2b876e5682694c0f12ad1349e1a182e89a4b00f4ac04d238616405a690c5192a41347e0bb95309a3b06b4a9540278062009a31cc1c50c7118ee0dd863a9a371c24ad441a983da06a268cc10b2b69051e20881469a2f127c9854d15823a44c2689c06d23d1344628b8d7c9a1f0d9ca4d4081830a0202686c0212289009e00f80269a07143c87e4d01a5ba4bc267dc107243d1f0e08393028f63017c7ea45b381e64732195c2d52aed0c0e19583031b110cae10d918b20421d44023839b19d204ec14d8ee88607086c8c587b10fce18741878f0d20be1f0c181823704c233ec78e84e90b663ba414f81030d8a0caca684cfb8436462c3d887e70c3a42b48c78ce88b6718748ed90210ea233ec004839b0b6533ee30e91db0f621f9c40c85b3853633a20e1c1f1024e070c2d94cf98b763e6265bc3130cd248ba542c6e7267521760f1872510b90a061408a85095212942508cfa85030a0465b84af0956340265bcf43096233e2140c2811e8932d674d8f12995311342404c9f8dc20f32647c3210d021b22646c5590dba1812645c3b711ed32063818fd098ff0d1c105844098f70ea49cb83da98f31c2ca108363081e4e62633c1890b552056a8388151ead0a061408f4a98c30cec9e04c5d828a06d260dcc1b18ba1a146304c1b8cf619fc62d4c1998be319433c8c62977732dc66f45e78a2647e209dc21b00d60b6402380870f52179c3af874b0e8643c409d824096af0eb40b84b518d524842589c6730cda0c4c35f4b1180c2120a3e2c7c51a5e34ca56ec587024a4f7256dc2c5046929a61aa837494bb0674a064a5b9f0e15ac9b249c39c8e37dc0bc8cc087933a7c1e48ea893570a7c18ac31504f125b60fe8fdc92d70df437487209203178c41a4393880a0e4a47bc7d10e7523d61ff87d1286d23961f0917891bb0f8439e48ada5a2277a44ac04908e6558404e482588d6157a331c66316f611a45e0482182f205ec63c481b89f6323a409c1d30405203e2e09330900706048b647e582fe54ca352d4e52b1e1a923e8c43d0876539c39c407580ea5272039c50500e51f2e03093af09051f1604b8d2f1bda0b646fd47c1812e0b5442747b9804600cc0aa45fb82a2053c2fd47b580c246623d7c96b0f5e05040a288dc8f5f24bc09f8a5a8f5b1a6c9a140c18b2e1ff440087dd0f3a123406580c104051e96283848d2b7e165a3cdd1570e751e1e0f9831508311dce843958f02e11db61f183ef16551d1e28185c88e830604aaf879b22d91cbe08f92908da3140c64646cf873613ec6f946a382564eb234fcff3294e0f62349c3c124d918fe09381a28c7b01649e6463b824e07940d14639820e18de02c80b08c6b0ed47ec46279386084472f45d1a9221bc22e5c69b240916e633982ed0a32429a2d8c037058e0b3418993128b4f012407981af19160642292c3d50b71130e15e82ec897f308460c8c1a8923093c9d4443182a2494a210c69b0e710fde34f919e873354fc02f9540872f) (q (ReplayFast.packedGroup 6 0x45e238acae515de2b542a28715147221ec0a285c3130121ee414855b14fa16341dd8f868e2b151431a940513c918d61268fd08a5349fc642863488df14a42378b7516fa1c5452288af1a564f944fb471596fa21fc0c588ae8df3220c2028c8a88df14a408c8b8f08de1b9c5c586f9149e1c54501823d0b8642145344715971634ac38a8aa28df31514446818b1546170c4ce81890df2319a431c5e514a637c4371867710c51c562e1899d03123f4c37cc5c711c919f62e189768a5314a42d6c6e716f914a65c081190a5211bc5c786e717622eb46d6823716521be455185ad0cf91be61ac83e31eae38146f882a10312280c4ce80ad815a0bb236cd5050d9114a65c08119171e11bc29486d90dce2e9c354867c8dcf1eac38d46d9a57e2e5a33ec70b0a8a1cdc2e185c718ce26722d6c677282a1b24501831d202e0bbc4ce8097072a062491d8a4e8a53151429485ad0cfa2ca437c947d0e2919f67ab82a11c7237fc5d345ad953a2d4435484b50b52171c75045298a8a178c54c8359222111be5788db30e35063618882cb216255ba08cc18d0caa0462231d1c520da546a0c6c18d16c50ec695f8b76831b2e0408c8b8f031a0aac5bc8b7d096e4afc5bb86a10b8e16a436c871685574f545c9418d831a04641558b7d257e2ddc3508699045e35242e384b507c20a842d486e107950aae08c864b171e11b46b98b90831b2ba45788ae515c611b46d98e00823304640c68b6116be1934856418d8dce2e3c0c68b7110be2baa154c12f20d106365c78119031a4f545bd84b71ffe19e43268b76831b2e3c373811916f24ff46b9864d1745046608c8b628317220c38583b082331b9c4ff8b7115c621f45bc8b7b10f62dd425b8b8716ee1c1c0c58b1b24563ffc153867713ee1cdc2e385ad0312263c441887f0e6e48142ee85db0a6e0cc4a72820b014a110414e8118831712dc739922b1ffe118c23782ab055219dc33e852903163d7c2d686e10b8e23741e6418b8316063480c45298a520c9c3654b879ad22dea575ce73170d27fe3738b8f08da39cc5d68da910691b9e57590b116a22bac373854313fe41d45af49ff96e61b9c5c7846d13fe42aa373caeb0cae1aa45a886eb0dce52ac2c485b701d603a49d0873d04ee3e62858c6e7295616dc8e54ff583e61e6a575cff50c9a3fd45758b5f16c242b62a2907596ca2d9c2f1926f046e3f44521938b152a3a0c2c68e2912153f461e08385190a25aa575cb73171e11b48558ff5171e27fe57589ff1fa211b46b98b231c02182c2c682371d0656ac54e4fd19fa2163483a4aeb88da2baa831c20b0b893fd644186570e0e17dc3548b5120c61ce433785890a2e07dc94d83112ade4e847fa827708324de42e250ab9ae62e1209ed415027a16a284ec58d1c0127fe23689fe9fa31c047e849ffa13a35cc4ff921b14954276700858d07823e1a575cd7315d542662fb86a90ce9425615e940b03252e7e5be8a19173d424e46b823d1225424684586f0a11b0dac1ae8152a117220c8845085ab5a2df283fc6a92a293d864418f60a0e711b458d45539106091c4ea85fd0aa541b62fe954aa0cf029476850638d523a8282fc5d30b09414e2df8b62a08b0f540d2504191060544a49503f886a49da81dcfe50cad40c622290b8a05709641774c75990e328c63a8ce119ca43cc67548c586ba2312814c6852795409681087512a2d408e27d848ca03f1684264501d87c64e047ab5017815a0bba805c0bd00f540260eb82029c2754647095007846e49ba802c2c507bd3ff637883d72ae923d61ff944511e93fe6a7288f69feb09fcae54fd58cda19cc18995749bc30c446f0465d8cba1b1a7e3c4172b1d1a9635294e5240900a601a80291d4e45bcac14fbb89ae205a7d7c09126d9358e1698d629f331cdc21149a99352004c85f45b78b6e145ca5547f981b6332c20f46959ee21fe427f82f90d8a1a527c8c25d29ad154e37885518aa6154401c4edf8116023476f4f7189fe1b142984f6d822610d41a74f63a236579c30a4f4b89e6487a7a2c1930a3248d27a1c5f126d13ca668e94cb00fd3c762ff82bb0cdd3be60be91229da30af41754c3b986a30ea703cf631ff60e9a6dbc5192a2134e6049934a97ab022489440cd89f20404066914a977b07bc1e995e2930b03ec03382f90a1240a24b9cb67177a11ac5ea48df81aa03a429f43ef92e60fbc4c2465d89aa1972462c3ff07b11e1e7038f908eef52dc7ec841a8d734dbc51242ad871a23140a288de84f713fc85542219b6e001a038c41b2886499a00ecdcd003a52dc3bb92091c8601c47ec838506fe38741b082ad1dce414469c827b1b0e3b4475880450362088403586b90886275235cc11f01121d143c891b50d710ab67ec837f06c21ddc15686b99e0207cc0b842ad86fe0d841c28fd91b9a0074a5b87772412390c44386b91b0e06c41568ed11a62039c0b847778eee0e1412686b88ef71ce4a73873a8eef0e141268dcd0eee3844a5b877b1dce34e413d8ed11d621e1c77c91e51e013be60f484350616348c20c835b0e160eaa3c3c28d06811dee6e68d87008a1ddc708801d296e0dbc18e877b044a3d8c6988fc51d62039c780838b1df2390c0d88f1d08761e1a78ec11d22ea409277cc01d24060dfa3bdcd871b9a1ddc00e94b706de3b443bd81b11c8654e4099837e8f0f) (ReplayFast.packedGroup 6 0x2a92355c6ab0d5a03b23b6c937151224dc3b68ad4926f24dc1f18b0115490ebe9cb83ae85574f1c93f856b0555063634d818d08410d361a68fce88c71c24919418d831a118a54ec3c311e91f163e2817d18dd2a56abe87388a93154c2a44a8f865e0cf40764331832e0cc253ec5db01d929a628984f494a716943e8477b886a1dea527ca4f02fa05ec6578cad09aa32c2527ca4d02f233f468584d51a0d2936734923d1cd923164628a399472135c26a8d8094733c2426d8d84918b361c78d84d91e15217ea5a958f1fc506d638093ed29ee06d43cd46a59922394a31ad48d2019172e0f9858a8b5b1aec39e422f821e3e220dac0e90d75046608c81b507fe511411783b1878628e219cc85f170508be2d68119036a08bc31a859f07fe51141d885292b1e346c19c843f020e22142e9870911ea48142e5829329662f4c90092070346161c01a931a8cfb1ee41c146358692188e1ff9445286214a668d86a4845f1eac2948119036a0ffca22859f0b861c2444292052b1e176c2e9814701da2314117891b133a37ec527422f823206d429485c30e1223d42cf888507fe4814ac785d30bb651140a380ed118a055c21283c70762293421f822f0c6a19f487f85750cae188ca1548c587fe0d744629337272e068c90394391f5600cc01a86f11c3e47dc300467d9baa367432b828703be185c1f88dbc8a5319f408c81b50a52221233ec119036a0ffc442958f0bb60ffc526867d087d2936a22899b868e266a33ec3ff288a082c07694f30cad06d60da86550cf9220e4418d389497220c7d74a4791063fe22a8c8830aa123d644188f4948b220c7c847b191061ec23bdc8830ef50916441824492eb220c4ba4071910601c2521c8831bb928e644190d091ef220c47b49ff9106436a1a5c88306951a8e44186a293fb220c55b45fb910617ea2e8c8830ba10fde44183f68d4b220c35249fb910640da4fcc883251927de441953c826b220c09a49e59106493a4eec883151d275644195d88e1f220c387434591060d124cdc88321b926664418d5c932f220c6a2499591065152198c8830661264644194e4931f220ca734987910637aa4c0c8832985092e441824a92ef220c8d64965910652424aec883290d243e4418c1691cb220c4ea48dd9106510a46bc883288d22e64418d7a915f220c862487d9106354243dc8832535218e4418cce90b3220c6aa47199106488238ac88323511be644191aa8673220c19c46df91063da2076c88301d900e644180388d4317045c5467d8f562e5c08c81b50e323f7c54c904d172114a62e985c4885b0a3c36a41b5836a2dca155c35d0e02103c93441b5963e0aac216813d0e0204641088157132606d446b8145105223a41b1840f278e3a0c1dd8528836b07f40a081b50372061c04b81fd149220a454c83bb2a9910b65ca813d023219f4216891103fa4bac4fd467d8556264a31ac1450282235a155cb950232170c5c78635055619f4524846d243627ea33eca4313ea08f49f38f53283e2a52155c6350b862e3c5b1811912020aac15e907f283a2a7448a9237149518d609e811906ba10b407285ab1106332c1e08f9f22de52da2d5c5fd274911be236890a885b0d7434943cfa11648d21e6cca514050ee61888420876b4f0c2de411996e604642e9811920a604f45c788350bca178c5c8959117250ec638586f8827b1b9c5cb41198232195409e43758dd21bb41af84211f8a546a117c71912ed046608c813d06ea2dc45718b7d0b86263c1d881890d4208bc2e383e1193e16aa1bac13d02322b9c3d5837517010e4e1678e2306221ce21bacb970a8a170c7ef899318ce171c3508b90827b2dcc5ca83b9023211bc09e83b507262e3c1e68a4713f2243c1aa8143047a0dd21e6c11908de04f41dc83b507260f347c3858d0b860f3ca768992879f232c46b88b92126051453443cd88de0f0c09e4393823211bc09e83b9076a1c041c9882f079a2e0444183bf0e020e4c41788f707c23e1c2c685450b8610b44bb83590ab60f3c09c83cb06fe0e1415086ed046e19bc93786a9132d0f3e1ac887b12ba218c4cc43cd91060efc38088f707c20e4c5c18a9b06b2170c7158994877304f423781190b860ed41e783cd0b86264c1dc842d080a10ec21e958f0fc10ee64c983b90a8a21ec9d18a2c879f046423783cf027914a62b583a8885b3e1c2c6854529d621ec47443cf877e170c126888726e602ac8d343b58b862b944c08545076a28e40a28e7d0ab60d4c2c68fd714f90ed647c83bf1f0e16342e1898129da2b9209ecb7308de046438a813d0b860ed41e6ca47274626421dac5c3027a0f345938a4d13360ed448c43cd827a170c2a283cd10f6259491b88b8879b151426983cd0312151463385c724524fb49b2867707c21b1c364950d079e0bcc51f8859019a10aa1e6c5c312ca19f4741858d1c5222e21dac1fd18b904f631a813d17122c744fc83250b862644a0a86771f9a0f8421681fd121d04f643e813d164e0ed455083e30b8638b44cd43b5a4fe16341da85450ab604e47ec413d879a151443d83cd0a8a170c1ac895d130e505409e88631eae19dc25a8999054219c21e6c545115e062463385c727da4d9433b83e10d920f341e786df0c0e0b4c29489dc915f1514294867c90fb2e74590940513f918d65c085450c6921ee0c48c672876))) (q (ReplayFast.packedGroup 6 0x336e77b8cda97332e6401a84ce9b5f3cec2568f309b4b18942b64d4d8e1a3ec456e4cef99de33c667884a3095a3cd2677cf2f19de129c7954c718bee43b2635cc7118d6128c6a680071b5e06bc6d250ed9d0a27f401c4db1a4ca44d49234daf9b5e128c6d846358dd61bb437285f318ba0e0c31a8adca18703a48064f1589da098c36a4d61806a120a69fcc5d0c2932feae690ec992f386c65f8c96944f430c51348219a7e20846b04cf38b8611f2678ccf1093e33ca671cce31e2944de4a38527124543ce8798cc0a26305d4707512995422b8a892cab722472a8408c507fa19e10e25d2cba520fd446e4bb8fc50ce5444648e924312354426759817d1bed43fe23e8483089e4c4c01a85fd0ce60c4c87f5105a96e108a87fc2c702aa52da87bd63f214a03c46c350f58d5a246a5b3c8df0bce27ec90849159232245448e867f11d12d965b3926f16c93af632689aa998b261c3394cc3998633142578ebc998712c42558cc291f33d4462048e991f223a4ad2891c9e2b3c549638ce8a1e73ab42538eb080df01bc33750ef8cde19c404a908a877f0efc22050eda0aa0e12870c0611909437e23e8aa09def564c77b50dd89c65322763c37d06be26aa663cec7198d436e07880f91ab13b1e75f84ad1d8d404e0799012984739d46b582d71d3d30067728ee3094633524e4cc0308ce2f624aac95513923004a768c22a1a700d40128154a1a3469c1c250cf81ae039c10750c788f24962862c50f1835430e5078e7b1441430601f803d000d2e969968ba4996b03e410349ab935610ea550ccb51542464c6734ce3a182339c2528ce2a18312a496250bf843604ecadd50bd8a6e0a0285dc3bf14c64d9421d81131ef12ece376845e974b2e945d94e19854e283a577cc1b21f21102550ce19093e3382500cbb315422bbc4248a008f0b03ac3c24e57941a2f9472b8afaa1730df41bf805f042d42de18686baa1630184588803502a942b67d490f8a1274a9c12c8e2d9c5a0e1249bc3bf0c9a194c49b8be921260464615846b215735cc6194937867624dc574824d1bda469a849cb1d21262bb454f8baf265a5692849cc2b210b11ac646507fa6562eba4a5d38f196525164a2894aa0eb19dca0a50738c8e1bd637a8716862f0c5c39c505f8a961c2482f506d811e0bb2829c35f1fd54136049808f21860baa822d4a90b0540de2349072a0331bb41b0835f0c2a3fe623c847b00713fae3748e231bc21ce24ffc9ff0da93f461ef89710c7d35ee6bd871a9f9f12647dec59f27b93ed646d8daa96f33f249dd48d397f22efc9ac8b78871b234c0aa42ad855a0e344994faf8dd232ba53ec5dd14f93eae19f8c589ee304645bf4f558202052a62cc2e905de3d54aa74a2398b20c945114b47937a4ee45a34f5981e23d623c9cc690f2531762f78c5c8bf7332c2fd432b82063dc2062c0f10655030e06280c28b9f13f42e74f2982023ca2750c1011d41206e07c881a9f2307bc8224f6d86163db2634c70918d12e8608c8ba09bc30f446f04f69838e055a7afc3d5287116e62dc866e84d703d413543f58a3a0fd213dc2f904f5051e07381469eb301248e946cf894e1b3a3e0c31d0f811d1e0eb87468e5f060c39740c381864ac27a4c0ff2c2d033e0eb80ce8b9f075c2e74f2989f6554a750c1d704090fc60ef83f093ab51144ea4995a88a2652125c24b195939b62938f589ca734341d54e2d80c2469a715c0a726bd38a64b894009bdb01640298ded053d377638686ed1bba2592056c24d110e49b41af80ad234e02ac702c2ef1c0a0bb2056c0ad202e381619782ce9bff3d1c77986c51e9137ee89594089bd711ac234891e95eb44aca784a0988d611a457a47b58f6a28248cc47f981ba1fe26eec4990c8136f629f84f49b53094c03083849b3b0d748cc87b504a6494a389c7130dcd3616209841110c52c065808f9e9af738e4a2b4d65a40a176c4c84d5d87fe2a52172c2e524f5355633d8c4c8d7b144c35e4d51a66e4d4c0cb953b01d9351637586ed0dca04dc0fa8d3983e61cea695c5dd22a127a62d28f28892302a424849d993b227a2683cd1b0a520354105890e999f5104acf8fbd0fc132c6209958e82bb2ef40f7815d06fd327e6568253048e327a657c6ef06c24f72656c37d070a05444b24c9fa08225941bf4c9183ee07cc2c1469582061a5242ec50b10b919f61af867c8c470d0c3114c8b8f8e006a586c84916193216a3c8154937f153c4df4c7984aa560a12bc36324f9092612b8249007131be09594a2964f11e45934c678be252024dfc71129b5250e4df81fd128531762f987868a6714d429980ec982f478427a48d39f9251e204cc8bf124a02644694a8386b62a0c7e4948095530fe4554443d841210f2165c2cb0ce12e4e06a80d90bbd2e2620a80ec970f01641774b83881610340764b81874e0eac20591d696eb38440bc8ce696e307dc0764b619c5e147c9a146b592ba53640a946b38d6a1acc07645498e16103c2a48c7896bf100c0764b2792ba291258fc95d0de117ee1de94b706ba3ed4123825315d22c7c2fd85f716392c7e351940693fb15344fe4b1d86ba3ed41de8b0184a63efca5b8aeb824e0552574c35d077a49b2572c1fd1ac9052e0b9814a95c71ab45cb4ad59cfa2df255bc1e91fd6083a544c33b2a9e4dca49bc3bd110d1ab620e81191c72) (q (ReplayFast.packedGroup 6 0xae00e83bd0056038428d825903364a9c44786df1f3e0e141be8cad26f211343748fbd0c8a071c1fa40e1868603841458e37038e072417582090622341c882451b9c1600ac00e83bd193e0934936833b006e00d42a686e90c6100ae01586531c1600741de802b049600dc36f899702c6146c12a89aa8a3700741de802b1c16167c1048ccf04160cd47f280ed0dd2552428d8cae932f0ef42208e0b003a0ef4015824b0be6167c1478fe50dd232bc03a861482c700d43868fce805700ac32a816292ab071ca5b4163877a00740b1802b088208246678e0b1a0e25541bf86ef0dd2167c2e08bce92ab0ef400e81c7088100ae00e83bd00560dfc0a8814f02c6382c42683bf838e0efa426c65713fa327a015c35f06ba0d8437486ef02c6382c00e83bd193e18c411b802b0c9a0efc104820b199e33cc4aa884d171e49bc5c849558dda1ba43778a47289a31a422f484d88760f843768785103e115488d884d185230ac6fa8c30909b182c49b846b155e2fa45f38bef0dfe49aa40fc6e90dde544c2c546319d7a0a7c7de86310cad058e14781628a6b14d450f467595762c0c6158a17109a30c229ac535158919ae5f284671795058e1a481628bf711a42358a0682c70ef400e837d0dd2382c7cf8cad070a053c0b1835f297a1bb418e864d066a0d1c33590c500ea125c22a8a470d7e19d440f8ba50d9217ea40fc1cb103d24de616846b17d5207e27a881f0f6a17562ea90aa903f13d44628bca8f6b11a42358bb88cd70ef400e837d0dd2382c7cf8cad070a053c0b183470c9a1bbc81f83f48bf728045d545d5986a39ec72b453598aa2c3462743f594c6453c2c5919103ee359429a41638dd21bbc015cfbd0932195a00ec3bd07ea1c0c00e953f06b600aa00ec3f50caa00742df81628a6b19ac1df416387ea194c1de83f50e06121c2c681630a6a36a471687b51b3a091c147835121fe0efc21d83e1156e04642ea85fb160d17562ea83cb054e24dc4aa45fb960639ec57d45d591a2283450894ed12c1058e126816326e514d61de83f50a6a00742ea89972176101c20485fb077e3bdc856871909ea499479845fb9c161c0c1a3828f01da0e141be85db18d2403463645d59c161c0c2ea835d296e3e7c58e90b90f72094c14786a3190a0efc21d85fd1f520ff476745d59c161c0c66d8aef0bf6433c55b86bf08760d1c147887d2c72083c1c2837d0cfa3fbc2ea45fb9c161c0c1df8a63066a0d1c1478f7d24e6475c1c2837d0cfa3fbc0fb85d58dde1bb4a5e84f52532162a29ac64d07eb0fd41ad83992a8254fc1de8ae88847023c04a80d101be36f21fac423077a1754220801d07ea3c542fd92651f7214d408384f48bf7192c21145d58692108e2118ef11c160fd41de84990baa0e141bf836111c917561fa8423077a126c02f837b048e1894876449b8c620a7a211c3f5003a0ef48628e0b08460e141bf905106c201d427a845511c9108e00e83f51c16126c93283350676503c211825504a644ec27a88df103d108e93283bd06fa108c03a8c1689370fd424d8c1b077a0cd419d940f27e617ec00e83f50e1a0ef437786ed00ea55d427a862b0b7e4a621fac01d1c160fd44e485bf077a41bc1a494e91d8e091c1298b650baa0dfa5b2c59f198e4434351933129623e724e4ce0b07ea40ec2eac6ef1dc1108e1de90c70cad0fd638683bd0846091c12985d507ea0dfa2eac70d0d46167c56e44238e1a0ef41be83f58dde272200ec3bd19b20072015d0b9187d007621183f50baa2d941de84870ace15bc38185370ca61934147824d04a611f493283bf08764fac7d4849d006a115c0aa835d177a2adc08c801d18ea44dc0158d3a96cb0ef424385670e063e7c1c291a7004a4c6c39b8cdb18ed19ae9398a628bab175411b83bd07ea1c0c21185370ca61934147824d04a611f41df843b27d63cc41ae94b7163a32140aa812707be19ac55088c516c93cc61de91248bab0ef41fa8423070a469c012801f06fa1bb4377867d1f3e1c0c3268ebd066a0d1c19d82c70baa42ec52384090bb640342c545d58e06336c076806f099617142ea858b240216f26a6c59f234e0094a52849d218616121facd4d051e0fd47988e0b08460ef41be86ed00ea185432b4f3187ea35347058423077a0a3c32b837d0dbe3b8637489c986c23ef21facd4d08460ef479883350bf61c3419d8537051e191c31283f506fa11f457186ef2aea167c3d5866f0e264f0c47c8f4f1e8e3b847a6865b13913cc62118537077a191c23e91289a9b108c6a68ef19de2095432b4ef1877a0df414f835f1de1353670584230a6e0ef46a6838506fe4934129847d15c6259424c8aa09a9b382c798805f06f6091c351859f1a993cc638683bd06fa0a7c37786310882167c9d54ef79f521102778c31520fe09e2211c6550845336e3c28fa914c5108e1a48422998f44342cf858280eb36a403a4cc39986331a211c59f084531d663a801c8d9f010c3674423877a108c66cd53f2a820e641ad8ae9842e1c4461f4423877a10ec22081e9219e2ba42118ccf20be1712667d10d29de05c2574c3bd1f3e095423e83bd08823ea487e86d50cee10ec0f4820f01a252dc7cf805f048e1a8c5748ccf06ba433c38c83e102aa00d40938fa107be0a0465b88c516da3fa45b74cd799b6335c25784b11de1335e66c84ab19ad) (ReplayFast.packedGroup 6 0x1ba41ae80ad0e42069a056c099110e09348d3805924da0d7440f8a0102c602b429b90931c5a0074108858d0b3e193405b88e9154212249328ded063a126c89b86cb128d126e20d8bbb118a27844ec90850bc62acc9518bc0816f15bc35b853708362a84429409982c602641ae8b008133058c04c80b706fe1ba400e87211af6069a05bc49b003a35ec05b8655034f1eac20d8f03150e189a05bc01d1af6084405b822301c6069c329864d0de6094c0aa8fc90e0651e2379c37d234e1bbc3748361004a2b720d3c8d511fe23cc71a8956816f1ee400e90b9201a1ba41bd8caf01aa245204cc16301320e141bf829504a60d8411b82850b3e194c00e858d0836084405b81a7109a02bc82880d529be042c0b892b311d2038c37990851b5a24c2426c285042221e4959817111be213243cc41b0422038c4688d4b1192230c45b884911692136142859f083615bc0b894dd132e19344268853974a1db4782484d8836084443c888b08c2182c379cb47109a14d205bc59f0ca60a1400e841b08fa02dc3798a0711d11bce29b801d08360844900856f13f9026604c849b80a60a548d3409982c60264129859f0ca605543818c850c9a3f2204cc01d050a167c329887f11d21ee4166870306fa38b48d386ef004a016404c86f310a6162c8f090c50935214e1348f85053e035c42948e9883608443b68bbb11d2246448b867b12391bce3268ab681330a142cf858d0836084429b8a990de6038c89b8e931b1e3b64797809905ae17ea379c53715322a849e1841b177623144f089090c9a42144ec8bc10de62efa48ac0e7132e126c444487f8f72007485c900d06f6039c06a887e86672be45e4896d1661058e00e821102c649b412688870dde1ba4376836106ba207c50091a71c5a424c012805905da0bbc15b833d066626841118ac515c6193448a4ac58422088c071841b0dd21bbc5628adda7ba5294aa44ac58c9a2d9c3d5888c9343403456e80e911be127432687ab1a7a2b8a446cdaf19e90cce00e841b0422167c44683330c9a2b1455b89a0958b3e148f0858a956f13d49328aa08667167c29b8a991542193498d83329533106c3b68bbb1221223600e841b0ade403446f888d09ea19a41418aa10eda3a1c77e8ea91dfe40c4782488da01a237c2b782a1111a2a8454c8ab71eae2b9a55bcb2116322c8c4808b1a940309343258faa903f00ac8c7810f05dd1dde24c8b1282c7058c32a881e850b19542cf4163850a094c3bb863106fe055409380352172095412390ff003a28040b1864d156e01c41ed4ab78c9a094c0aa812b006a287c531c70315b928060aa812b024e16fc01a82110b3e1c0c6388a630836287c2c58f7b1726337455089a18eda2eec48a463186ba25942d886308eef207c32a877691cf1db47814777903e121c14282550a6e007440f8253016e091c87f82370e0628043bb896500720dfc638854f024e51e42f08a63083626843b68ab71c7e10ac4738d7e956f2c8458c90370c11298e93380e91aee39424d0c25504a602dc11b82950b1a14dc550856724ca41f430388c51341287e24e913524ca03ac1654777803a094c108803502aa1ddc14a92b312211dde00e8253006a05543bb94b7016e095412390ff052a281e29b82112566038c89b8f2f1b1e1ed404c4a018422480485c8d0d0ade0d741bd81710a36035466e89fd90f21db46a5899291cf06bc4c9481f850a094c2cf8163103e1eac123801d042227f44b2803906fe31c409388e700e301c4a468c9091cf0a54111828f04fe239a4fec0350bfa05541bf94b70dd2272422a8cae903f42e437786e90dda0d744b2881f195d058e142825504a6091c32b816312ca31c20b1c54d02c6195a4e4d4950cd9239e56b8e1311cd265e07380d5069d223e900914f07b5222e43c84610c16278243cc41b18d60fbc6774285870a0df47cf81290dde1ba41af82850caa469c0298fbd1a9a126ca5e8d48850b38b41c291a700a6009400e8f9f08360df41af86ed0dd21bbc0948211050a035c06a80d9058e05c443c85bf0a6e223c24e888b01c6265a445c5370836222a447c01d05f63e7c20d82111392038c326888e9393088c446c64d0b3d21e65e7866f0b3e193435f428585f6106c10888790b7e14dc142888d01c6223c326888901d612744cbccef1229223e29b8ae30b3e1eac89b8f3a911b14dc20d82230b3e193444480eb093a222e550876d177522261a795b2850b0a140b84879850a05c45e7859f10f203ac43fc34f28b921e62ef80ed0b1652fc24d849c850b039c07482c7069e19bc142829e909b393c73386c51cc5207e22a8fd48dbf1c243578b6a8aa3174c1ab855120fa131c3328965277518c6376839912c9172e60c86c88a371ba437781f70b9513060b8881e87eb0b1c03743bfa4ae29121dec5fd21de3e6c35f4399898219ca1a1c6791aa90a2e5f98e03183909662af8bea805733747c48053070900761de801d052a00741c290552af5007600e802b04b255040e3906e84b300acaa1802b0e220ef41ad83992a7e466412c8031011e025406880df0a7e13d4145864d06862a8443c888b1112240443f428b8e22466406880df0a7e00c411b87ab0b3e0a2c14083438e2209fc8b283aa851722347b3888884b300ac1cc835b003a0ef4aa0814f2a7e213414783be81c32e8c5d5936f175d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x332c64f835d24da03942fe83d91aa2348428e85ec805f0264015835d0f56167ca5b888f1f3e09546658c9f052a00bc36685c312aa11f41118d3d222100be32b862b1592170c22890bd15c500ae04c80e1193e00742e085c31ab6024c00f802d015a43bc6bd88b10ca6037c068853908fe037404a802f083619543268163069e127413c84c1067200ac67844bf96622ab450592d517b1038604c85c301c2280405684bf0ca21954571864b1af616c443085359ae639cc62d44bf804a00d401b9313121243bc26282c7297a035c29c86d48933300c70c8afe88b7234c5fd938686733ccc7958ed51e5a3bb475c865b0c3a288c5a940e18132170c04c80ad01c221242268499003a106c19c86410ca6116c0b18535049a207c443865312d614dc2c685c1171e04e444584bf1c062fc45fb867f17e514d600e809901c21134056884909320ce4320865308b6221c09c824d103e25ac0b1841b0b1a189c29b841b1116421436e860511a5116e04c80ad01c2212424c8339006e0b3422d801d083602b4320865312d608dc41a853488b7026405680e11092113424c801d067219043298037059a1c7422b85c106a2058c260841b08b614d633a853488b717542358a0908d217ec6f88bbe8673116433640e1867202b404c85f90c82194c6798339015a17e432086530a6e116c00e869924da0df42ad8237052a0a043b680e08d331bbc5d9455b813202b419c85f90c821c743298537003a00d401b841b059a17040b184c119de0a5443387768983106c29b8ba509823cf47998edb116a156c9fe84d515c227d2320c01d1af6106c82d8c190b3e1eac7a045f98c9a17e4320864708f913063b6889088b7026419c84c124da1ba422d85c11731130629b80ad0d321934329844f08b612d419c801d083621a44448891098233ba448c41b174a22d42ad8fff1e6611b45b44889803a1db414084c1852a1302434c6990ca60ce401b85370c9a0264227845b003a00d420d871d0b8213340b1877701d603646778889046e0386070855a8d33113c22e80ad067200746bd905b083614dc3208c191e723cf4799849f172d0ce605685fd0cda1a64326844f11ce116c19c8869052a25aa434c537003a0a04260823711851306531838486731a6429b864d089e239c263845b003a00d420d858d0e3a1ddc26088870272058c677833911691dde01580d517264fd2260c6990e3a3b5c32684c08d33113c47380ad0d32195a260c4c50bfa00d401b809907ea039c2604699889e17f4320c5370c8e2b8c38686410512167c14040ad8132170c04c80ad1092007420d8777193e00bc049801f005a387463e85c11ab61a646bd88b70c9a22cc450889110aa21bc6fe88688d33024c06e851d234a1a6424e4777813202b4424803708b21ddc48b8655006e388c4f9801d1af6416c01b8e23089a009428e841b0ca22b8c4368f2d1daa1264a4486c1230202cc1868f2f1b1a3bb426b82d51415245e34c89c9049a3eaa3bbc0ad01321ddc31586b68eef1164424851d0eed239e12a82fa9093025422a8c9e8b632c3c62b8ac7109228822aac55f0aaa15621dec5fd073316c41cc40ad815a170c04c40ad815a19541de48b7993e3e6c06e86c089372c2c5a683e315810ef6056865308fa02b4326849b077a0262333c0d701b21afa1dec6b711ce0df41bf824704a6053c1de9257116e327a1dec6b72116199c06e83bc91cf1bbc376845f24ae327a056c59f015a3ebc93640ad803a02642cf841b11ce02b2484c5fd1391239e36686510f5611f45718281122e00ac1c2837d01ae03540a786ef0dd255d40b88908815b007404c859f09361eac29b88e7015a0a54015838506fa034406b808329be053c37786ed06be327c1638cc508bd02b600e841b015a35ec82d4915852a2a8224dc49b0132025464f8037091e27cc443824d1a4223a60e582ec893725a404c8095193e23a476b837d04aa113c48a870d0b3e126c366891795c60a54140449b8a321afc35b80e7098e126c8358582922b113c45b48e98dd223a4657490992121b3429b48e78836239a484c01d0502463c65f829b05120a5456b8e131ace276a474c8e90dd2026404a8c9f08b600d428c8fbd050a193435f86b701ce131c83548e98dd2026404a8c9f08b600d401b851912d2162c2e08171099a039c7de82850c9a0fd2469cc0917fe3012464cd770386499a461c8b51186156e5cd8b9d17422a6c9688b20867317f42ad855f1c06150c22f84c70671230e305926f08da25ca45bc7031eb522d65bb8b7b1ee22c6c9688a96911733dc79984ad1e792096ae982e88b1f2784331858f104921b6430886d17e903866d6860b0c0e038423585e317f120d66d6860b27fa234a2c7d05b0b1e198e5598a8b07ce0fac53f41638eda27840b189d88c0b1814331936f17ce20d44b9487f9af6306462f8b55274e2b2a43cc86124de334462d486d88ce11ac5eb486188d211ac5e14849909231421dac5670769214e7a88b96909b0bec4c38fd48dbb1b742f1855b17cd20ee0fe8b4a8e43039c06a88888de70a548684627974a3c1224dcd0d02e10cce3568b2915460fac5da41a78ade2a820b1c5e30c0a4d642358a09154e0f8c59640b78666268a056cf3b19ea129c79b4099803a02640688ccb0ff200ac70e821110762eec430886c813300746bd809924da) (ReplayFast.packedGroup 6 0x113c22886e91fa90c6e18d90ea883709fc129824706b6007438883bf07560e9c2fe816d0ff2239220ac3f70cdd0e66845839900710e5e385841504e60e9a130c2610667178c31042bf9f3e332c1ad85488503111436742678ba61c2482f8d390f35063634d87091bc60632120c69b031b063439b41c58b56410204cc1fd12c101c604c865100e102b60fe89c080e3026405689f3054200ac1e0801d00e207145848abf1eae2d2a0e2c099015a27cc150801d00e207141208b0b1eae2b02120c01d005601c41e08099015a27cc15081c52486099c1208f5711d9099e038802b078223ec120c59515c507165a68ad92b0e2a320e1c49b150237ba056c02b078202b400e80710132192c5848abf169630bc61b85b11435030e41d89c0815b00ac1e082670f5641ea038c0990ca200ac1e08267015a156c00e8d7b00e217041268099067e405c1ae82ef24a60704061926701d213340e289f3054213043d5859f08fa31148c78661038640a45d38e7b17f9070e4ab8bad17b2293c64b40c398a22f5c6258c5727c6307a038c0ad049a494c04c833f05de0164133835d199600ac1e0801d21a62bac1ed859f00e102b604c8651015a039406140ad80560f043d5824100560f0406185c3003a099c2cf81c30cee02b41408a190abe04e492982370aa90a066258c5706663f9a120c26720f5070e061802b052600742e0826706ba130466592530862053c84582810cd9030e01583c10b3e0074061835d09820a4c92988c921a64c6c2c140c380560f0400e809904ce194414c8293053a0afc1088d7b24a60d7426090b10cfa1eac2cf940d15d6016412081c30186232a137d40d04de18fa15fd25306ba0afa1acc9071076262a15fc4c121a6167c3c3866d24ca160c6bb931724cd0a0668892650b0509be07382c912e1099e32580988187364c13380c31235066e483826713e10266137802b078200740cd8d7b01322d6c6328ad118324e9a04cc01d00560f040cd8d7b0502026412a826f057e175400e828100560f040cd8d7b20b60e5a15fcd7b20b60d6425f4281857e066c6bd802b078209bc60c828118be318ca0a8a2b0bf60a84a244281833600746bd802b078209bc60c82bf06ba106c1f0828107d60f6456582a11145106e015819b003a0f041cbc26f06b34dbc43f42bf803a066c6bd802b07822d641378b550bd22d7454986fd0cf60d7439483e107b20a84764426f8c8e02620cdc09904aa007401583c111ce0a64137841b03360afc5ad8ad118ca416c58a8359072e28a4ae882a128f50e5e1cb82a110ee49848ca439786b251ea0cdc01d04de00ac14c83c1057e416c0cd8b1716ba2b4c1ac8ca514560e5cae8419b803a00ac1e0826f057e026432388e704aa0a64302905b0be20dbc2fc86412056066c80b9261015211fc9238b1308a203a428f81710396163a320cca50d7117e6302905b0bf240ac93092470cce3d2a313caff2b562ac22fccca5144a17e44b14605a0b64dbc5aa458fa59a4952137c09911ce118400e802b078209bc15f8bb112b22d6c5688c6515ca27342e08c251886301a15fd073013109be04c88e704aa494c030801d0be20d7413784612bae191c01583c10dea0afc30280391816434c2e0858e8c0b11847e08c0b0b7e163e4ad94ba857f00ac1e080990c8e156c37a82bf0b1e505401583c10132191c2ad86f5057e22b4512458f8cfe163a15fc01d00560f0404c864711ce09542f8835d0dea2d5437d867f0c0a17045a282bf166d1816929806106ba1ca41f08aeb07b517ee126835d003a38a419782e88bf34b4447989df0bdb07f497545d5962e2d74ad58ad28b634074937458f959628d4512455b86ba007412682bd26220cbc714426f95b60b141378e288983480493381f307b512fe6bd8b1716ba2b4ca4c8f5687e307f44b1436fa4ca457c3364333969e2b1c1f58c5685032d641f58ace84cf208465d82d90d49090651381c30186364a0e1ccbb10421a9416c89df12c627c45728a2a818725442358934813300ac1e0865700560a7401583c1003a0a641498287097e185c04c85c30422494c858835d0b3e1eac2df80c303864c8c111853f048243d4356899d165220ec2154241842242c43d5859f050218ac38d8bed04822d1c620846b1bfd09067348e6f095a32ca0e1c88f07b633d470a8e65024e068c0bc88df111a43d2061c2112162223c1e3859f0f560f8419983db15d6049c0e181a300b2073c46f8cd71986325c17a8d9707160fc40619033084e39c427e8e6e81331eac2cf836f15c6170c20d821101323aec7778e651d2a33d417a821b0082099c3d4902102761d2c3a88d91048201fcace82d11baa05e47f7900d1c2912fe01583c10a6e1eac2cf847d15c61c6c237c8f910da3d1a1f7c6c10da90ce6486846f12250a9e2af849881330fbc33180990b1d096658782a71441038e3d5908517d9038649b825881330504071402f897e2be2015c02b06ba02646658c9f296e223c93680e50bfa00bc070866d0b82344422a82850b050386015809906ba49b40728ccb193e17f40b180e0844703ac9db41638a9a4e22070c02b1f3e0954665835d0132091c1298c9f24da03942fe90ed0cad02b659b8c0b274e2ac2017c099005e195400e864d01c2170c05640e1a2e20c649db40ad813200ac01786551f3e095423e864d0cce)) (q (ReplayFast.packedGroup 6 0x43bc33b819f076a10bc070419f985a067c363445d8e26039c017824b08b911be073802f04961c241bf83850dde1bb42e08fd50dbe132483c8455052a14dc891445d88fa046429b87ab0b3e11ba125c2550496239a1fac3951401067e2938bca805f039c017835d1f3e52dc9368253033e2bac7df419f805e039c0cf802b08363e7a0cfc0e7005e3e7c12985c504aa52dc384838d0e12094c123835d1996154c0cf8550870309fc22e402f87ea039c017802b07022a0a22ec02b06b642e41d543f581ce00bc015841b005e039cac1802a8703039c0178c79005509ce5b693e3171509064368b9e82bb09c413983f4805f039c00e802f072a49b41af85c5212605741208feb13e6195a0aec5d30dde1c2436f873b0f36156c24e851a816f424c32b402f8e12039c00e80b71a36063401785d30a961cec0ae907d2786370422e858b1df63fd2017c0b70e26063432a802f06b61c241c086511bf600742a1811910da126c10887ab050a25240568e6887031c4c05b818d0caa19442a180e7005e0e0411b85ad90f2046224dcb5526b22cc2017c01d0e2602dc32a818d0ca2150c0178118816f039c24d80b70ca62a0c05b849b003a09042e2459580a6163a120c7090ba609047fa936488bf1c2401c8f8908be03542b3879a816f195c63c801d0b62165400e871309362d2c29b80b68abb157430a40b7827208442cf87ab21a653e44a484cf015a293405b459584aa039c1c2458f8e12066c390829f0f36176c85b92a10e71126e073858f06b631e436f85ab093a126c23e81190a6e24541c0458f8dbe163c24dd0d3093a039c24d847d023214dc55080530de5163e00e80e70936195c2e285d326ca45640ae837f0a36499483e449b8e120954473849b0709157e01784c08abb11842af8c0317fa1264a248c0688431a6c2c784208a872f5c6288b0f138e307c12c8189269913065a78c51161e2b1c96a8a2084b3096462844318a321cda1dad085076a2cd2217d085282a28321dad08510ae2cb21bcc9c517e63074a76894e862f2524056842e862b1ae44a4883b085d09e63dc826e84cf153c5bc42418e12174c2a582670f361cec2c581ef076907162188c40826f351409b856b0f35066e13c8315062d039e120819b0396039c1498dd2833709040e280e705260ecc03887090532066c5c3838c8337090414983b3078253e430a859f0c69039e0e2829905260ecc03883c10e26039c32881190e12066c23e886d0b3e1eac0728e971de6289c15d82d31db9066e07383b300e21c24328811904821dcc38981c507820de409c829d05320a4c00e959b10da19f486986012776150c2a5826f057619bc0cd855d1269066e3e2859f1acd00be0178e2726b2179462d40e7848207141d980710e12066c8069087024a473c07380e90b59066e1e08657076601c4384824106f20a4c0cd815123c6167c69f419b8e2607141e0824106f204e414e829905260ecc038801d2b3619f429b859f0f56084482f819b04de165426086631ea2342c70d81790cea2d2a2cac95911aa241c4938e6d123513065d8899d0bda280a120c1c505260ecc0389253048213044f99053070513061d98071048219440e283c1098216542cf905e8b2b0ecc038829324a61c4c1e0829d0ca2046443687090576346c23e86c3050e0a6426683830b3e1eac6578dd719fa3afc74b8ef31dba3b7c70b93510096019c10d80fb0ed204742218c8a89831c2430284c106c22de2260d1cf0bf50aee7b28ffb0e7109061d9829304820e0c0389253038a0a641af8feb2ba109061499253038a0ecc03883c10e2600741c183610b2a090414e82bb0b3e1eac64442bb852651dc15d865686df106454a42bb8dda1ba43778fbd1eea1852120c8ff11aa23cc48392d512ad071614c83b300e2090471e95d1057613041b7837903890dbe120829905260bbc26080a5076601c41c186ed06de1a6c33685d5a1ba1b521b7c3c106de195a260c2990526090417783b300e2175431e8da30baa13041e0865683731ae40dc80ad12911ae64c195ab12f517664c58adf168a0d647ee45d5852609042ea8299262200741d98071078216c22eac29304820e0c376829905de0ecc03883c106de195c1bac69b0daa547c336436f85260e0c1b086ed06dd090612085c107660dd41208071078213046f18656898353e447344318baa0fc21b7c6e90dde0dba1bac29324a60ecc038838306ea1ba42604241850e0a4c1d980710482332c1ae92530b8a10c40a7908b15b607121f8cca507e210aa1b7c3b30782239c1b78fbc84830ecc03885d9048213061e084c10cad17562ea86748cc7273458a89590cc62d6a2eac0ad0ba91a96ab7939f0e71130647385f106de13041bc8af4898317c414988e7076601c41e0838306be0d84260467588564bac4f383e313bd19be4f889e711aa258c4b68a148cc725b461246418cde19c42fe84c88c0b153c2ba85fba0d21cea2fcc1a503de07c439d45d987661c2403845d591fe0f8c47943f187e223522d8c59f04cd156e263855a898b1314357866c8b2b05c4834958e8b1f46dc39b455b8bb21cec0ae85bc8a9344dc488439b80820e6a260c4c10e1219bc33682c71f7a03acac644c19f8251a438486b10d5e0b1c8ca958d1f7912fe1108db4893701842f895d728d23f04351884c849717c4aeb824b06fa) (q (ReplayFast.packedGroup 6 0x1c6014864d00521c3400e802b07660d6c13b83a700ea01c471987f880eb00a4015835b0766229c38980751162327a03ac02b07660d6c014827727de06a40b7870d074e0e54389801d00e2024c04a80d10ff2212c42a886f10e620fc4509099041a07f40c4886b116501c6014802f86b60ecc13b93ef114e05b47b0402b80e200a4323871301c630ba014c02b0b8600a403a802f05561c0c1e083811f3d00be03a80290e060d7466583c11f3e091ca5b82530d461bc42f08139046e1a4c32a8653005600740388f8702320a3c14a8d9d0b1a1e4c2df8607185a00bc7018be480eb029c03a80290e060f041c040a7816e01d601487030782194c03a80a7072a0d6c056825304fe394c0aa40adab06029e01483c100ea434c3dc86532162046438186550056029c11b824d04a60a541c68c850b7e287c2f08f870b1a02b47e68fc50ce2138c55040ad8cee2a8429186c70c0e0de2053c029078201d48698653216204640538c5901ce0a6c2f3931b1541029e01483c100ea1ee438186550ca6007405385950719029e01483c100ea1ee4381819b21a6194c858801d0232195450f80a700a61c8414f879b04d22a82053c0290782434203ac02907823f6401483c1110e00747c382110b1a194c08c87030caa02b411b8253051e0a5407082bb036a174c2ee856b0ace17e41b792b301ae3e140578aa108c2120c2278903042201d418c80a706f2155449940a78422182c05340e1815a094c12380290782221c7c387030caa194c015801d077a16fc87f85f908462394318854f026e4eea056d2630051029e4de8c2b1282059450b407580ea352c4608d73117d01d603a8d73210a24ba03ac8fd07c623ba014c07519960d7405383952b06091c1298a45015a00a484580e4815b01d40539583048e0d741d98fd9072a00ac05685bf04dd02b603a80a701c2560c12983b3072a0d74385840f28420afc09683a8814f01d41ae8ccb005601c40a085c30b7e1c246588d1b0d4e14cc0a7939301da19441338d9d034613d41ef80a7245e02b20a0c02b0b8601c4384814100ea0d74665802b031a0934715925303720e34055806105de0bb41978a7d152a1cdc2098863266629a20dcc5bf057a3f420c6c713003a06345a540ad86ba494c33e90d3015a09e20d3c54b2775063603a8071034e1c4c015818d00ea0a4ca5b41a78e2600ac03a9253031b06342df9337024e563c0d1418d87c20fc4620414180e201d41ae8ccb005609540a08f9f0b3e1c2431a8299050e18549dd847b21c21a8c80b8adb01c901d601585c300e9050612a9019070501d603a80b700e20ecc388838081c30ecc07040b7ab0601c203ac02b00ea02dc0a0824d24da27cc19f85bf0dd21bb41af839306ea0bba0a0c02b016e01d40a0835b072e3f1c68d814f1506194405b414f8d36388429989fe828302dc00e814f0e2619440a0414f803a1c240e2869b0842471406b83370ba905062608141023211ac29a414195fe2ac459b84991ead02de03a80b7029e1c4c0c6823702810636ac1818c81c7038c08c414f98f206320a0cc2f24de30da073c7b90e1200740cd8d2b0e72434420c830b00a60a7a03ac02b0b7e007403a824d07661c4c0a780e712921ae40a08626829f176418a81b9063a4f2203ac29300e902b62a58601277501d601585bf003a1c4c5a5801d0e260ecc0d380750b3e1c240e28949015a1eac108814f1c8a0b4c72641c585760ee4210414f862e053a03ac8cd00e9069e1d9818d80561c4c00e85bf038a262c56f8359168a039c7ee414f9316241c59b94ed1689039e4c5890702822cda03ac963141e2354a768a14805f2cf45098325180100ae01780e700ea3e7c129824706ba49b46658c9f029e00ac52285fd01c9053e01780e700ea0d749368ccb193e16ac072407581ce053c015818d1d0600bc2e080e7029e00ac1ad95831d4e06343828c790caa01d409c858d046e09fc41a83a707c230a4618936f0515063603a80e7029e00ac1ca958329723a9c09c8c790e26090423e859f0f560a9c76e414f80ea00bc073814f049a49b4443835f1fd623a20a7c02f01ce063432986551f0e1c0408c853719e6053c1ad958304fe0a540d383aa829f0634329802f0caa33cc0738f870a6e04640a7829504960dec55087930ad9092e0c68653005e01d432a8cf30b82513c0738f87003a0dfc1b0885f049651d464f424b8e021a642b384970e6e0546a7b86ba829f0634329802f00ea195467985c1289e039c7c3801d070a0df40a8814f0dde1bb41af858f08be067e0688f88831b0634ac182370e263a9c03a80e706b61c2c7038c791bf609043d5859f1dba16b412c418d803a1c4c03a818d046e095408c88790981063603a8713003a06342af8118831b039c1be86ed0ca21c4c1c2813900ea1eac2ae407581ce01d401580e18836560a03ac0e700ea0fd40c640758e1200bc073801d01c20e54126926d110e0d443768d5b193e131403a86531f0e14dc08c8c590b1a23a42e0831d05c22a3c150958f1a560f8433b939f08fa067c84286c907962bf20cfc8c515ee2aac7ab8b2e80eb039c32b83610dde239c03a8fbc81c3039c017824b023211f429b846f029e0544070824706f60a542d5916b1541038622e802f08de053c00e85c101ce3e1c2c6824b0232054409c870906fa1bbc3768fd50d4a) (ReplayFast.packedGroup 6 0xcf432986510a7e167c0cdc7ab07f1039e05b833d05060a64128861508f2194c328864701ce12740cd81f303ee14fc79f859f0605066e073833d04a221ec8368a8e81cf02dc20d828305320cec128861508f2096c3238a4301ce066c38883aa83370cec0cd40e7816e106c141829904a2185419d864701ce066e11189af09da176c29040e784b6094430a84790676290c074832f0746343c7cd94cd057248fc2ed91ec816f0cf4141829904a2185414d832f08f2194c328864705a2180c98d80b709261bbc542947f03e6039c289948b0335039e35f80e70d75124e19782510c2a11e412d86510c8e124c35f86bb0e16575c58f449384a2185423c825b01be257474e40b784a2185423c931b05060a6414d832f0ca6194432382d10c0602dc22e859f03371eac0cd40b784a2185423c931b0ca6124c2cf833d065e194432380b70d76324407340b78e6a1cc4197833b04a2185412d80df01d2106427982ed057202da249c33d065e1944323958f01ce1c24abe419b99c6066a20dc25109ce18521fcc29905060c0a1e5c5cb18c90ef6832823722fd0d96235883886730fe41db922c85f703e48b942db9af6231a160c61308f90a8e2dd954a84e31d8c281808d01e6484c3b7820104720a8c7e582da84b3111c26c86d120ee0272126c51116e1088611084be846b022c8de40718d1212ea037c06f0ca2575c1db80290e260932037c6532bae0edc0da8c670ca201bc1de807080df0edcaeb80290ca2191c63387110ca617c40da8023006e0d94a66827128a208d419c8db1074e0b042b28c6f0f5610140088eb308f601bc12c82fa80e31c4c2cf87ab00e10ce601c895d251100462cf8010859746842498f110c3a3aaa12cc339068e17040da825913360cec1a483b70052422c1658d710dde0efc13883ad1a46170c20d42cba4e2145c1654339876e0f2a17dc339118d090e7488eeb05b2362a0dac3b707f210ec141942e82d317c49df82bd05f6090c0b481b48bb308446d542bb87fe0aec39c94370bb242dc06b8313087e0bac0e48f788bb30aec54a45d599a62e9a15dd3bf057516e61dd93de833f007c0cf45ad8e2e10742d645b1976a2ca41f38af08b5b1bdc5d445a7857a46c22cad4cf147d163e860807a8b0b26040b845818de208a409989f68adb01b404685012091157e17a92d683fb03fc16c90f103fa0ca22aec12522561ec22add1dd294515564a18b488aa7339467585a5194515462b98fa084bf0894014825e8327492437681928a9b19e436c454b847a00a451b45438aea15f4114430f89b63e0418743af9ff20eba29ac0f51d95146e27c84d52151138e088810509e9131632394a489870f4c64e44c18ca6046224dc04300f653fc07c8e48893307a40f5936484f304645d0827916dd125e0108d608907035c8dd447b870e463c14d82951b123ba4747843d85ea10f2237d04b0d69117e0ef90a488bb144c35f4071877201c221ec13b25ad10c675685071d69105e6e68dc7093e3722156c2ad11c619fc3d7415182a24fb21d7c4170c290e7e4638fe911c5062636386cb0cee0c740c4424d88620cec128865326ce092c323853707722a24138843d049a02a42e0859f062a0ebc1a2839f148910f632987ab118e167c0ab8dd888634d9c05582510676405c329824b0c8e2a2413887ab118e469c2cf84210be22c9c7a142e7848a0b9a0aec71102b910bea81865e87670d9c1d9442198321adc6ed43bd877a00e4124847b05f5106e01180330166056439f441780ca0d1220ac47908f62572204c67f18a5101e299937d09e90886003822105b236fa201c565232d0ed61b1833f1da248c492482bd014a10341fa8414854f0d8c91883b52492102c1fa82a7067a419a1fac5fd0332422c12280a909850fc64b1813f11a90cb63d5859f048211f41dc85371e8d05761b394d880df01bc0ae8d31053d05be0b781eb06590fbe07683f726f60b2a1e5c403087908d61b282710452379c11a43c186c648c21c6c70b07190ee64298c40876b0d8c20792308767153c72543af8e220c545e7854d00710e5ea57822b074d0e5613f822b1a4d0e362079346870b0d2c2184383a87a25da1c0c59312450dfe204840713222774372869c86fb08f416d43798fd2452a1bac035034505960b28e0486df04645b74361a4623f6c98843598bee1c3a19cc41d11c50cde492892d08ce244a19acdeb06710cc636287c8862f0d1c19a8d5301d909e63018278862b00d44df42e5860a2172169c1011efd0afe0e885a685770af470f934885574c442619379011e02a415589771e8a1bb4845819924910aae15e909507ba540428c8330854f0af491a89710d5601ba145c67b0cb909e623684691ee109de865848c84df0be49da42698f6a19aa12cc71102da153c5e7416580b2059212ac0eb1fc1094e8678fa921fa0fba126c2092a8d092e202870b11ed091e2e9888484870af42dc41c5ab9e46fa0dcc2f7084e25f20dad5d500ba130a0cdce8f1d663c841218ce8831b1c24a3993ba8313491c93082ee82cb209431b80d7059d053e1d783da828307846804137aa3a491c16380eb20f1039eaeb80ac81c7105c5c440e19eba4e5c2c240b7a08a1602056c6b10d5e03b2053c05b05c901c629b8f20805f379c1c9402ba19e10fa014c02900e2332c01780290c9a00aa03aca1917d9)))) (q (q (ReplayFast.packedGroup 6 0x1dac06782988337043c752806d01c23ac427d810d1c8e04146b5808707f21d747a48ea90fd2418402b842103363ad40fe8eaf1906168499841fd821e3a940868e47020a35ac0438f491d52113c2498e9f08f207f20cdc10f1d4a04146b5805701c23ac40868e4707f21d7483084210ece1fec27d80ef03ae14bc361819a892719a46f095a3159242ca23cc04720c2021c0708eb101b20bcc9428547019e19647188eb50b761342210c0e11d62036426984d71d5e106e2278db70996120474f86590c264a1473a43f980ae08cc15ac4d309ae49747574233a5be07f614a8e748337038475884fb00da07f47578057020a35ac043810d1c8e043c75280ef052a39d402382d903361d7404f921321e2134c6dd81ab29f1066e0778f4910223aa41798e9f0cd24ccc6f08629033507f602b81051ad6021c0868e47021e3a940708eb109f601b407780d901ae135c22582951cea011c96f82d90eba25fc3f48f4905e612ec7548e9f0cb24c6435d8de10e62066e323919881c3042c0888d6b198207f48df81fd01c23adc0888cc1022a391c0858d6b022e3a9407780d901ae1d443a987550fd21d7c0cd82b5046636ec1fc8eb50836098c75586cd0c564c6c93286bb08863abc32c84d90a0612ea20dccc100ce00f40438d43086201847a485351d523a7c20d8e7525be43c426981ab035e3f046b78e3088370b0430984d304be0b4404f43f9998200f41fc8d4300c21b3429b84d325be027c73a82d105aa184c12f8e9e87f30f2c2b38eb2879712bc2548eab0757098c75642b583ae074c15a8eb51bee3acc254832f8af63ab215cc1ab035e38c409392fe8337038475b85230d9a066a119c7570f3e06cc10141fd82223304033810b1ad600f404381151c8e045c75280d501a206144e1817f016e3acc6dd81250ade15ac75684311d6a075c0fe86970ea21d543ee8f490a6a46842468ea91d3e3aac22184030466018401c41fd8222330408a8e47030a3acc4e1817f1b7615bc0928d430052528a070c1111982042c6b5803d022a03bc07081fd1d660cbc75a83ab1a860ae403d83af8ad6270a15cc3ab1d5a14241978eb5022e3a9417c81111982019c0858d6b010e045472380ef0ea20ae440881d11c610eae0fe8eb3065e159c75a432f83fa3acc07081171d4a0be433b81111982019c0858d6b007a021c08a8e4701de142c0eb8795208e1d541658d43211e044408a856f13850b2e6608d29138615bc1658eac83fb038475581171d4a0be40888cc100ce042c6b5803d010e045472380ef095e4af43a881fd1d6a142c0eb881083fb03bc08b8111021635ac08a8e4701c23aac660803d095e4af40fe87570f3e1d4c3af8755030a019c75280d901ae0ae471881af03a23d64062809d013608043ca8eaf1d3e134c16884270a1216dc6988ea91d5a0f4422a8fa085731d4c3af875101c23aac08b8ea505f204446608067021635ac01e8087022a391c07782b91e92204475481d31bee04b418a84d91d5e16eca9381a903560314194c3d51d3d0c5604f809d05aa06ac6b78e9e857303bc08b8111021635ac08a8e4701c23aac0fe87530ebe036406885090a0a3ab475784551d9a134c97392651f4e36ec2b9862528f21ec20fec7590f8e1d4c3af87551d4a0be466080671cea4b4c96f90f105b236ec26c81ab035e0ca47578e3103f6049c3ca93550a163ad2070c1171d4a0be40888cc100ce042c6b5803d010e045472380ef01c23ab428481fd1d6612a495e87510ea61d647a488110ebe1f1c75481d703a2074c75a8e311bee0ae473a90f105b24ba215cc12d01a2473c388839d0a8627e20fec1151c8e07f415ac1d70533074c75a825b8ad637da0fec0e11d5a142408b8ea505f204446608067021635ac01e8087022a391c07780d501a21e543b588110eaa1d7c3df908f00fe270c05b81fd1b7615942b8816d1cea08a44fc837b2945053e9738dba81c3045c75282f9022233040858d6b007a021c08a8e4701de03842b3856f1d6a270c28581d7211d038606c844d1f4e3ddc08b8ea505f20444660810b1ad600f404381151c8e3acc0c280e10af637dc0a785051d5e13847b582a30b4238c429b8ea30c8650246dd414f83a603bc84740e18222330408a8e471d66061408b8ea505f2019c0858d6b010e03bc06a8eb50a16075c8b992db035606bc2d080e11c61039e6608eb121e612b47ba8eaa816f391c66089c302fe40346dd40ab8c9a2f9a015c5c30ca2191c0148653016e1b942f880ab01ce318401582b51aba1eac2cf8157118e1082073c0ab016e17d42f886e50dda194c12885c30ca2191c014825b0b7e055c46387ab0b3e0044210828705320f14073814e84b702ac05b85f50be21b9432982510b861944323802902ae231c3d5859f0022108414c839305d100ae2fa85f106763184a57802b059d02ae1288e3b016e17cc2fa86530c8e35ec12d82ef01560d142cf831484b7094471d80290b860a6c14c828302ba00e40ab80ab075d039e20794af05d102de1288615016e039a0cdc6c71729039e27982ee816f194c2cf82510c2a13cc328865308360ae406f84f701ce02dc923828305320a6c18e847904b6191c26984ed033626bc26283031af60f2c60c8f251e4e362c6768e91008e12c48c1430392ba0eb20cdc2510ca6066a15cc64704a2185423c849d016e) (ReplayFast.packedGroup 6 0x3aa474f81fd0fea1fcc823875f05a654b475742d381c23ac407780d70cd20b2c96f8e75044a48bc24782d107aa0fe405042cb89a6136c6db844f1d5507f607380e11d6203bc295853109a6135c36181fd1d5d03360eb80e11d6213f407380ef01b201c43fa880b0a56134c26b84db1d5e3aac99c907880e300f403b81f901ce038475880d501a2411c3aa8d29257a270c0bf80b71d6636ec09287110aca34bc8118eab08861ec42ad403780da038475884fd01ce03bc75b80371d4a044c72382cb1d5e112c26b852b019a1fd43f982d30fd601c2165ceb7006e3a9408781131c8e01b407380e11d620b2c18790a30fea1fc416988070d1e173a187c0371d4a044c72381d701c23ac427e80e701de03643408683061e3aac16987f5101614ac2e684d30b4241e2169c0e7208e57f2165ccc1007a391c0eb808701c23ac427e80e701de033c82487510fe2411c69492bd0a5605fc75984d31b760b2c030925c806f021c03680e11d6213f407380ef01b2035417c86c506560b4c3fa87f30fe2391c3aa875f102205845ea810d029e07847548e31198209ac6fb803d1d5e04b418a84d309b605c475583a32b1a08a44fb401380063ab475a80131d5e041466080e11d623ad4073839b006e3aaa1cdc4fd0086436201bceaf0896041c72381d702123a9403680e11d6213f407380ef006e3a7c9848eca806f0174757810501c23ac401b814f05c70b8c12fc61304bd053e660839b1ce900de22580e11d6213f40738df28027041c72381d702123a9403680e11d6213f407380ef00261d443ad87550fba1fec765814f0a560cac74f844309a636dc75b4013820e391c0eb81091d4a01b40708eb109fa039c07780370a5614c419584d30d863adc0fe8e9f05e63b2c0099047029d07f66db93330c523b5a009c1091d4a01b407780d9002611143b58eab209e017420d414f81ce038475884fd091900de0838e4700da038475884fd01ce1fd43f89047006e2294067403782123a940828cc101c23ac406c82f705f20bcc7548eb71d3e19a40a784cb006e110c76b848f10321cc430b869e829f041466080e108423ac2001c0e11d623ad427e8003029e3abc22a81fd1ad604140848cc11d4a0be417981a71d6e3a7c3fa8db70eaa1086274842083fb3ad4001814f1d5e11540fe8cc1021e3a9417c82f31d6e3a7c6db86690b7e3eda0fec14f1d5e038475884fd097e3a9408981fc897f039c0d387f509271d5469241fd829e3abc06480e11d6213f407380ef03fa1d443ad88070ff64cfa1fcc1af1c6107f6723803d00ee039c0fe414f81c23ac427e80e707f21fd43f987550fd61d7c0a78ea50212044c0878d6b1c8e330401e81fd9a524af40fe414f81ce038475882f705f20bcc7548eb71d3e124c6b584d725be39d411284c51d56018c6928cc1021a12fc0a78e46898b4c7c8c485a10b4a06ac7c88e30897f0364068844d007212747d3863328f1124e0828cc11d6e03847588263084309b475543f981ce038475880ef0a56135c26a8d6b1d56042475282f907f1000e0708eb11d6a13f407381c31ad60414084810719823a94001832b034e3adc75782630a363aaa001ccc11c8e038475880e701de000c0c281fd938615bc75941a781ce038475880ef0a56134c0d3400380ce1fd43f88755019e000c03d41a78b12039c0708eb101de14c419586c31d6e18ac4b481a70ccd070e0708eb11d6a13f407380ef010e070c6fb806903c207f20e1c0e11d623ad427e80e701de036406b80d10386391c086963919823a9401e807d23061d6c26d87fb1d560cac1fcc2631d6d09ae660803d01c23ac427e80e72b5d070e75a81d7010e038475884fd01ce03bc0e181fd90224b6c3f885a10a56134c26b81fc83872204073c0e11d6203640738eb3096212ac2528cc11d563ab40878105021a11341318ea51ad6391c75b86c505f20fe475a81c303ae3e84135857700d237da1fcc0e11d62039c75984b11982043c75284a51d5a12ac75582631d6e0be427f810d1c8e04146b580870d8a03bc06a857b1bee01a40bd81d30e9a11e48b984d705cb36ec14cc2b91d5d070e0708eb101ce3acc2558eab0962330402b84a51d5a1134068895d11ba043406c8f750c5e098c08782e508723aa491381c284d7038475884fd010e03bc3a692db09a6135c2d081fd8b123aba073c1fd01c23ac406c826b04c618ac755856f0ace039c9328df71d6a043c082810d1d5e28e46b680691d4a35ac72382330eba1fa440380cf1a66173c17986590e463fcc74f426b83fa038475880ef01b2034475b84ff05323ad42108eab1eea11344b786171b4a18bc2b78df700d207841fc8cc104d63a9408481131ad6391c4e1808708f236ec03094791bba0b94af38ea903560c1417d44798366405497942e581aa035c06888dd12ba3e62135c0691d6a3adc0708eb101de035406b80d1063a1b141358d6b00ba041c46e895d1c8e3e6421c8ea9244e21d4172426b81c23ac475b86c505f23ad40f0806909fe03bc0438ef505ca203475486910cb237841358e9e87f3038475884ff01de043c0828ea51ad60be4043902f07f110860708eb109fe03bc2568cc1021e04147528d6b0d8a136c6cf82328533159c0fec0e11d6203bc8798ead021e0414086806d09f6127c7528d6b1c8e3aac04383f90eba1d7c0cd8eb705f2)) (q (ReplayFast.packedGroup 6 0x38c45de83d30986082c2e993b0834f000c0a7c39d025e473a040c0030dda1ba437780e701c23ac406c80d701a23aa40408d6b034e391c086887d19823a9417b82051d660a640ed81df1c6237dc2bd8ead056a34a43a887dd204654b42218eaf05461604269814e856b060c9008dbb06c647f214cccc1007a021c07380ef2149081675480d101b2035c0d38e4710fa3a9417b80811ad60434660803d010e039c077856b08be37da0d3cea90006039c07781f903aa069c660810f00ae3a9421c82f7040a3acc2b3856b1d5a37dc4d4827782e6097e6dd80290252528a102c1a71982043c752842705ee07540408d6b010e000c07380e11d6203540688205030205ec6dd8df70af64034756895d00da110c13b4205810e20c480941a783aa02046b580870006039c0708eb101de019c01e80711d66061400992bd0ea21d5c3c088110f3e278c1f485b3221e365471881ab1bee0f5c904408181c23ac40828109020e33047528e47084e075403880811d6501c62b382d31d59004e0c2905d2579000e07380e11d6203bc00180711d66081466080131ad604240838ea51c8e06140d38eab056a097c14c92bd1d521d5c21381d52ad50ad627f84fb09f23adc7568eaf0ae615e42748a588533004c6b581a71d5601740388eb3040a33040838e47030a038475881091d4a000c07380ef04be4af49c2875b0d861b143fd8eb70a5646442698ddf1591097e0d38eab002635ac0838e47040a330400180e11d620344002803f008236ec73a825f1d5a206c6fb857d0aea157212fc0131ad6041c7238205198201c4759800301ce03bc2bd8df703a63be20d3c0711d66081466080131ad6041c723818501c23ac40848ea50006039c12f849b0eae1d6c3cf87fb0656146c75b8eaf034e032c65a8425084e3aa439a93272645004e1028cc100e23acc00180e11d62004c755829922124c34197429980263aac15a80d101b2000c06b82991c8e21f47528205198201c475980e701c23ac46948e090ea21d6c16882d905aa1fa43fd8e751d3e449c9178eb70cb219a46998eae80270ad406880d90006035c14c8e4710fa3a941028cc101ce0ae40098e0885cb13e475742b9856a034406c800301ae0a64723887d040a33040388eb301c23ac488481831b7604942be857b0aea44ac3d8814f1d590ad600180e11d62135c75784db2bc23aaa14cc205198200f40388eb30006039c0708eb1257a06143a987570eb61d7c3cf87fb0b6638c415a8eab0532134c26b839a8533039c0708eb101de0354973809d0a5636ec27c8298856b081466080711d6600f407392bd0eb61fec3a9875f01c23ac400180d509b6462428d92e705c9081600180e701c23ac407780d5020a04346b58e47056a3aac26d8205035606cc0d78dbb1c620ae431f8eaf0b4213e41bc931e840b04146b580e11d620ad475584db040a3ab40388eb3021a391c00180e701de46243b187670f3e1fec29580cb2abe05ec18ac57b1bed0ad61028ead000603642268550840b04146b58087021a391c0878ea500e23acc00180e11d6203bc06882b51d56015c18a84d309ae3abc22785b72aa255c415185a11c6206bc0e882050322046c09190910afa37da102c4fb00da1e5c813878d0ff61dbc3cc8d7d0642081218ac0e11d6213ec0868e4700e23acc00180e71e521fd43f990470fd61d7c8bb81051ad6043472392e71b7603bc06a809d062a06ac0d785a1061f18fc71842b5821a391c0828d6b01c23ac426d8f290fea411ca974071800601c4756830f1ad6106c15a82331d550afe8238d2e8467038475884db021e3a9407382bf1d6e34d43f9875f04650afe03680e11d6213ec26d84bf1d520afc99844bf821a391c0878ea5010e3d243ae8232857f038475884db09f601b407385a1057e38c42dd87d11d5d0afe02480e11d62136c0868e47021e3a942a382bf05ee046c08f8ea91b76203c0298154856b106c1878d6b01c23ac402b82b50836043c752830f1ad6038475880711d5a039c25f8e7525be1d9c3fd8d350337066c75b44bf8836000c02b85690ac21bc4308919888370c3c6b580711d5a330420d80e11d6213ec07380ef1a4a10863ad87fb0a55053e7528e75029e420c96f441b861e33046b580e70926134c001830f1ad6038475884d71d5e136c755844f054638c4aa885b701a2036406b80711d5a106c723887d1d4a13ec03685690ad61bc46fb866503b21e5475b441b998203841698eb087f338c41cdd5731d5d0c5607780d525ce027464182e4861f0384758800300e23ab40828cc1020e391c169c56b103637da12fc10519823ab407380ef008601ec3a880e11d6207f63ee8d2e80e3159c001401385a20b6416a8e751d3e018c12f40039d6a000c75680131ad601c4723810d006e09ac7574037821a330401e803701c23ac427e80e72306044c752810d1982021c03680e11d6213f407380ef01b2035406884d309b60b2c4b48eab1d3e113c83c82f3099619640fe87b7209e1eec3aa876b1dea053c0ee8df700c638c4096858483fb0b54179806d055e4a1410c8e7513ee124c29a81dd03c238c40968df680e300dc043806d01c23ac427e80e701de03640eb81fd019e41243b587f100e2413c2958cc109a6135c26d810f1d5e3aac7528057083507f601b80e11d6213f407380cd1982043c75282f705e6) (q (ReplayFast.packedGroup 6 0x5572009c1f900ee06144e18eb30ade01dc0fc81851d660ebc2188ead02fe36ec4e1812501f200a4a518eab1a86010c90c91a0800b021c163848f05a23adc04d8305205d000e3ad8d248003034406a80030dd2004c72380011ad604146608037035600140bf80b71b760d6c02c846e800b00046b581051982019c0848ea5000a3ad40098e4703ae0384758808b09fa000c07380ef01aa01c474f803b05a2425c0dc87510eae1d6c754879f0ff6130c10390a31c620c845ea407180ce075c27e8ecb0eaa425a01dc0011ad60414660806702123a940028eb50026391c0eb80e11d6213f400186ed0dd21bbc07780d704620b1c7fe83d11c623aa404484272ad900de0008d6b02123a940828cc1000a3ad40098e4703ae038475884fd01ce03bc01b879d0f3e1d546a08e9f00e2126cabc807b1d5639d401d82e280e3000c0008d6b020a33040848ea501c23ac40028eb509fa004c72381d7006e1e7c6a08e9f046201c409780d501ae05fc05b8dbb06c60d6c02c82c7014a054a01bc0011ad601c40848ea5020a001475a80131c8e075c0708eb1000603bc06a8ea10406109c754839d016d00060028eb50026391c0708eb109fa039c0778087006e14ac3f987f10fee1d7c3cf809f1d4202740008047007a033c73a8cc1051a3a9418f80a0813f027c6dd80131c8e022c06a81ab035e0c3a01bc0e11d62136c01b8eaa813f038475880051d6a004c72384fd01ce03bc02281b3021e3aac01b8abd013900de04580e11d62036426984d720f23aba009c0051d6a000c06c80d501ae1c640898d6b1d4a03246dd80370f22027c16882d500263a7c71881dd04620b1c0d8811f22c5027e01b876101aa035c06c87191ad60434660803d0116038475880ef23f63eec04f8eab1d5e134c83c4037819236ec06a80d701b21c646b5810d1982001475a80e7208e1d546948175030637dc759856f1d5a54b401b40c98116001475a863b1c62077400180c9044e035406b80d90e3235ac043810d198200f40898ea501c23ac40028eb509fa039c69290f70ea60bdc17c82f30ebe3aa475b8e9f1bc20f44163866905a23eec75740c981aa035c06c87191ad6021c0868cc1007a044c75280e11d62001475a84fd01ce03bc73a8d2521ee0b643a982f905e61d7c75b8e9f1f76027c1658eae81171684064808b1c6203346b581af0362391c6dd810d0226053c02f829e829f000c2d080c9011638c40668d6b036236ec0949102819b001400186ef0b42022c2df85bd1c6203240d580d1020e391c0d68dbb02520164acd815b06f60d744b2835f098e0592045c0c90356038475880051d6a13f400180d502662ef40d08ea907ae0d8c0f18e9f011635ac0828109020e33047528e471a82109c3cf80b71969022e00180c9035604cc06a81a107ae3a7c0458bbd1d52278c0028eb503c60334660810d1c8e06cc6dd8053211903360708eb1000a3ad427e80e7007a58fa064c0cd1c8e04340aa8d6b000a3ad40a780c9038609ac7568037806e3aba0a7c0e11d62039c0028eb509fa05546b580cd1c8e043466085c90926202a066c1551ad6038475880051d6a13f400180e701de03540eb80cd1d52053c6fb810f1d561724405903525e6097a087c4db157a4622066c0051d6a075c0708eb103f205546b580ef0336080c75084271d4a043c66089c32a523acc2b780cd1d59066e0028eb503ae0384758808709fa039c07787990f42201c3fd85cd214614ac39187250d86135c75b94df1d5e19a44f181c3102201b4756415581c23ac40028eb509fa000c06a8109020e3a9472381d700e2053c75484271d421e6440385c8829f04bc1ce817080e3041c723810501de37dc4e188130f3a1d540384081889e3aba009c0030dda1ba437780d705a20b5404040058006038475880131d56053c0aa8cc129fe1d443ab875b0fba1e043f4879f0ff634bc75685670af63acc6fb8005229a3aa471895b103be04cc6dd819b1c8e18ec2d085bb263e3aba0cdd10f0a3606ac9aa8eae82ab053c0098eab0006039c0708eb101de03540878105021a05547528d6b1c8e3ab404384db0af637dc03481d308f209ec6dd8eb700a6066c3b08763206a1e7c8a688131c6206ac90193628337000c37480e11d6246248fd81ab035e0b4416a8e311d3e3d7c990414f829e043472381551d5a159c2bd8eb302f637da0aac0131d5604141198d6a829f004c75580e11d6233040a782811d59053e2b3857b2211004e0708eb1002613fc27d83ab1d6d02067fe8e9e80e3330407390968027000c0708eb101aa02040098eb30ace15ac7568df7029e055466080711aae391c7d1914d1c622ef41e984c30416174c73f4155829e3ab407380ef021e04347528e4703a626a417c819a829f000c0a7810d04ee391a0a7c00301aa035c66083af02ea36ec094806102aa0564105835d06b61062009c081000616340a78cc10026061488481831c8e0e748868dba829f163400186e90dde039c0708eb101a2043c02b8ea5029e161c22688dd12ba52947f686170e461cd434a8eb6829f000c37486ef073a04bc2bd93dc802702040018cc10026053c6fb4013834e391c07380051f461d5c84b4005834e391c0e9800301ce03bc6cc881d229a0e1c0028e31252a109400941a78006039c06c80d501ae1c646b58d290ea21e040d38df7229a) (ReplayFast.packedGroup 6 0x32045c0091d5600040648d431ee63ac2006c4870f563aca004c009001a11f4001859f0c9e14dc2a48eb0801b038403092ae801303447568eb301163304254810509a6039c7d1800d1d6213ec08780fd1c8e3e0426980e101a23ab40308003000254b42468eaf088600249308987162201ec6b585f50ea603343af8e31013a45340d582171bed043e27d84a91e521fd48238755091a002495e400d800613bc2708d6b001a3aba082c0d11d5a12a4001800129e2113c757800d2a5a35ac3f18639243e07043cf8e47035638c4a9481d11d6a557ca428eb08117018404540e181a23ab4001812b024a049c7e084971bee38c426981d902ba45343c590351f461fec3ce80e11d6631742c1818d0b0e171c38194c714f2039c66090551c8e3ca475884ef1ad606bc079872b0401039e3ab80030952355c6948eb109de35aa070c4970b3e1c0c06dc60d28f10346030913b089a11fc26980d11c62036c0708033023604a40928df701ce17bc74240e783b211340019265093a52948af8db11d5e03ac27b8eb5229a16943c1878f0fd6065425e83c7059e22a2070c0292bcd036e030844d25550346030913b0122049c1a2844d08fe170c030913b00523d8a066c12703764d8400e8f628193000425691c1198102deadf8598803f39d40018cc10da63a9416c81c4802734a403d8d6b01f6470c752400d8952112c2808df31a51000e00080131c8e003466080031d6644240c181e71b76443410a8fd70f55000e0068cc10026391c0008003041e079c6fb81751b76084400e8f688007000c0408eb0801b000c75880131c8e0004006801f0103167c32a80378b8614da00fc20f050a237a006c0031d620034a508dba801b3acc0018eb121ce3aac0098e47000205dc6fb8f8d0b86003486e8eae801b3acc0068d6b09b2164c2438bd0801b004c72381c90026391c000820f231e007c66040038026391c0008003001a00dc660920d0e9e3ee419d8210806f00340098e470002083c0068003003f004c72381e903ce37dc1088175087640b46dd400d8006004c002c1c91c8d000e0018eab000a37dc00680db01d202dc660910902ea36ec030801f089a2c447d3849d0ac617bc2e894792945007e0018eab000a02dc6608df702ea36ec0be80131c8e00340f28e3103d23aa40f58eb5003e036c01b80e91ad603dc2918ead21e60204757844f29e216fc6e086591a263a7c3348eb7244e1c945c68b7f0b46156205bc00301433aac04fc001260d020626b8a52801b000c75580051bee004c7238001260e33040ba8dbb23ea007c0098e47000a37dc00080031d564c1c66081751b76003493b820e801b10d48f840058026391c0f38001001a05c480680211b7600142b78eb303063e2466040059ad6004c72381e7001a40346dd8045240238c40d8801f02e200b401b802101ee148c0008ead00da0014757883d1f1243ca002c0131c8e079c8068dbb008a480471881b102e2046c01a8021006600040408ea903b6406c74f830711ae0012040c1e702e200b4185843510b2088c3848384801b35ac0018eab003e003404081ab1b76011407b80870a46004c7238001260e330403381831d6615bc2b2856b1d5a43cc75a8431107a3abc04a844f013e0124754830303c6278c031881118463252024c1e7232e183402484d308f9027e0d58d6b1b76011438880131c8e0c1c6f391f31d524d1c0f180048103004c72381e70fc100360ae80131c8e079c00f80031d5635ac0008061260e027c0408091012602547188e9f1d5e00340d5820d02a610d41ad8b56801b330401e80f70a46329c00687611d6e411c1318ead21e654b204fccc1007a0184291845108a6113c2268efb1d5e3ab487995c51f65020603091f30605015609294a2803f000c7558001260e000c755829f0c26018c660801f005235ac0098e4700021f2c6dd81751bee079c02484d309ae02042404049807a58243a9875f01ee440404e401f8a46000498390f3131a0a7a001cd6b01ee000426d8003093e12b47568cc1052a3e2414d8e75004a3a9416c92df26361d9475b87c705f2587a001cd6b09b60124230852300aa027c00180a1012a3abc27a844708e600a4016801f10b605640a18dba81430c74660806709b603dc04380131c8e00dc13687530eb61d543af87fb2312205c29681ab05a21b0c3f08f6d039e3aa4a5686c8800701546608d6b0fb6000a04fc05519823a946b5849309b61d843f687f5102e4b7c69a82d105aa39d475b8e9f044a32dc18982c91d5e1964b1b40559ad6022c01280551cea136c14d8ea525be1d843b390470ff634d475b931b1a5e3ab2045c0011f1100de27f84fd1d6e263c75a40138002004c66080371bee05cc8e08dba80b307f43e9403b89b6225201bc013198200ec09680591d62022c7598181006e36ea045c001260e3aac2b7829505363ab48c78e751d4a35ac16c8d1680b300ec04880131982000414a94a1231e0a6c73a8dbb1ad63a940c0808701e606cc88f90f11d663aa43ae856f0ad6444c7568eb508623adc03681d725f100ee0098cc1000200ec6dd81811d660164038c0211f1101662b58eb51b7600049838eab009a38c40d68cdd231e39d46b580f304b23abc14d8ea5223e43c4754875d03e605c42b784031d5a10c46e7806d17aa0be475b403b8026330409280378052))))) (q (q (q (ReplayFast.packedGroup 6 0x48c426982d10e2a0c2c75b8ea509fe0cc205cc1fd1d623acc0ed8d6b001e3ad428b85bb214e3aac25580091b76155c02681f1000202540768003017237dc08e916d0eea1dfc83087dd0fb654bc756858923be134c2398019017629840de8f551c8d02ee32c82f1078e0b0c1598e9e8173003c75a85bb0a2e0254000812d0352473c1b18b830759003e0fe8eb103b635ac75984b5001236ec0018207017202ec0de8e4703ae030408082030f3a1e6481a88011a3e37dc0f6812d001e3aac27481590372025400080ed02fa132a007c1010006075c101879d10021de43cc8095096a00246dd80010956200c005800f0372004c06740bb8172076c6b584b503fa3ac41038eb3001236ec001920d09d23aac2ab88ba8173076c6b584b503fa3ac410380511d6613f404a80091b76000c00081ab241a134c2748eab009a155c25580b90a561fd482390350fae20049078d1f08e616747568df7088635ec28a92090afe25745c040b983fa3ac475981db1ad606ac25a8207241a13a475584ab001236ec02684d30e9e13f40c38003017602e408081031c8e3a947c682e120a237dc74f8e75043a05042a085ae840f330407e816083fb16d40fe417d8cb20bc402894d100720b4415b82191e3a3a7c157946102f903060048dbb0006110c22784551d563ab42ab84a1018107f600081db1ad607f475a84e50a1a3acc0048dbb0006429c2c484c91d563ab4221855709421e920fec4e5012a16ec0f882a3071200d401285fd1fc602cc91a80ad20d5060e3ce818283b712d40ed81fd1d5a081675980091b76000c0008f8900ae2ce475541fd9d66499432687aa83b733040788160839700042729180838703e407f81c1998206ee14d8ea482c3058475741b98fba3abc00185150a323ab475b95fd0c361c5c2cd41619d66063c7588cc10962000c0048dbb007e058403d418f8002437207bc0091b7600fc001850d0a1e3abc64d8eac813f433403d403b81e2389200bc0031d62005c04f8eb301ee056401d8cc11a5205863ab87d50e26166a0acc4a503723ab207bc09f1d66005c75880f7001236ec02280031d5e135c04e87670ff605646608161094a3ab47c7829b04c63a943628eb682c300246dd80451d623abc26b80f7013a1d9c3fd84f90a55056625880c8813f3ac407b80091b760114001803b1982027c7579141194d027e00680168077027c00bceb100063aac8ea8cc1002e127c2558ead02b23aca00bceb11d56000c8ea8cc1001236ec00b8eb300760564756403ba3120afc3b04017a3121d843bc80f70aae45b400b803a82b303dc0048dbb008a159c75a81350f061d7c8c4809d1d56134c02b909a826f1d8481a8135801236ec001856f02b101266608e7500064a74752400d8372003475884e103190036006809f1981003607b81bb1d5a13ec0048dbb008a113c0018d5700f6409c3a887530eb61f743af87fb091a005c0e08df70ad63ad40068e47009238c40ee81b120ae0274821818f0b42134c16883c7282651a423e8e9b026d00360048dbb03660032024c44f1d5a06ec07b8003001236ec022807b0eb61fec27d87510fba123400b81c11bee07b42b58eb50aca01b4043809500024804024851901da04d417881611d5101267568003001236ec02280f700f61d4403680871d6e0124754830502c1012600080488383000c6ab8fa309f602540048dbb0002206c8a695b125de391c7188ea91d6a0d2c15187150616134c75b90d71d4906ee2918001260e43ca0dcc4e724ca00048c0847d1d6219143898643077106be2e19396834f074c0048dbb023a01a40d98045011a000c00092f30f0640d47d1875f20061e74973814909a61364755805708fe52142218eb504e21d220cdd2f31bed0656004807f1b75063628680010a71060e00089fb0a1a00246dd87912216060c75288af06160f220c1c0091b76047c0e887910322168400089fb02fa3adc00181651d520c440c18ead08aa3edc94c85f723c1060e0e8808900da1424098417d80060c3418c8ea502ca3aa20bbc1d1001236ec08f8df702ee330407c8d150e5e1e4475581910b423daa0bbc0091bee36ec08f800321ce3aac8b691870ee9059607f90d482b7483ca2f916c82b354c46fb415589a6135c23f805d1ad5053e0048dbb000607d40f581f11bee391c71881ad102504aea7f909f0a35044e02192bc821f191c89d410589a613a4172852a801b03c40018d29001a1d5c75a879f20110386287853b1eee190c65440cd9d6e0be475240c99a5203c48e8408b8d861b4c3668ea51d6e0be43d3401385e203b2006c101000600f469487530eae1d7c3cf809d194e16cc26983f88013000c00080091d5600348e08cc1019a391c0098eb129fe1d443ee87811a5e3ab42b78df7229a38c40dd827c8027022c00680cd1c8e002475580012382330402180c91d5a004c3a887dd234254b427b92fd1d5d004e00180128193143c142853e8117033472380012382002475580c91a86022c75886d31f724602066c001238203340048eab01c2039c0648d4301163ac432490d323c1039e001891081c300048e08cc100123aac00181ab01c23ac40e591d51ad50386a508cc101f2072c0048eab2942330402181ab000600046b580d1013a1d843aa8d291a86170c8c040d18002134c26c8661090627ec75740cd8b3e) (ReplayFast.packedGroup 6 0x4af404b875713c61e7c0a7888280e7003c75480730142026c17b81ba81433ad40368ead00d20c5204dceb500163adc28f800f1d5207540028eaf011a00246dd80010ed61dc4408875f0f8e1e6404d8d6b011e014405081ab035a02bc71882d103e203b418690391d4902860ea80051d5e02344088799000605940dd409b83aa00246dd80030366016c909816504020b44752842501a5002e0078ea903aa003475980051d5e02340048dbb060a002c755809b1ad60114079805b0142025c8738cc0812f019c04b40a1801236ec04d8d6b01e6003c754830503aa00347598eb5000a3abc04680a11982019c25490491d5a345418a40a18016028204dc00b1d560034759809b014e02c68c78cc0814f017400084b109523ac475684ef01c1026e0078ea9060a07540068eb3000a3abc04680091b76463c6608067007e03e404bcff12579002e0078ea9060a07540068eb3000a3abc04680091b76000c2ab80151982025c005805980b213646af4097800a3abc046800d1d66003c75481d5060a005466080091b76463c6b580f309b256dc3b5407381fe06ea00ac067095e03e47f88112801f00347598eb5000a3abc0048dbb000207dc007851110f63a7c00a8eab009a155c22380731982019c25780f902261d443a987550fd21e8c23984d91ad6023c38a8eb7046a42840e881d30b4238c46fb81a9025a2e0c8e74073801236ec0068eb3002a3aac2ab8eb5000a3abc001800100e63adc7c987151ad6024426c8d5f023e38c2039c0091b760054755804d1d6a07dc000800f0a2221ec74f81f9000a3abc17f80730df202440478e31039a20ac6b5882309b2151a039c0051d5e3a7c32d8eab00023a9414a8e75250a1ef43f7807309a614e200aceb5001e005466081f70002144443d8e9f000a0a5414d8e751d4a025c75b86cd06321cd435e91a32321025e07f821d000a3abc0048dbb0002196c34391330d86441c6b540159d6a07dc000800f0a2221ec74f800d1d660014757808d001236ec00180f9002a12a41e58ead1d6e15ec17f949f1bed005607c80091b7600fc75a81f70002003c288887b1d3e003475992bd0ea61d7c00a8d6b0366026c0628c23051e3a9200ac75320061d4483080091b7600fc0fb80010a2221ec74f80051d5e000c047913f1a321c5412686f905a206ac75b88a905e23a9487d82b1250a00548ae400f801a3acc75a80051d5e00246dd800300023ac402d81011ad6023c38a8eb7001e330401f812b09624af49c28eab0ea21d6c362805d20c21fec7528105016635d405382d11d3e39d410e90fa801f016c02c400d9d6a159c006800f00b60164879400f9d6a001475785671d5a1404036808d001236ec00085110a7214fc269800f0da61b347528eb701fe0be43b5875f25ce13c46b5400d801a3ad202dc0091b7606cc00b400f83a6096a006c5671d5a001475780091b7615aca9680971bed00160028d6b001e391c0048dbb0366063c00b400589d60634758800f1c8e00347558005001236ec02d85670ad63ab46fb84fb093e468404bcfa525e5016e0078e47031a3ac4080800d1d56000c75a81d700b6080c0d5920d198253fc04b875080b7025c3cc400f801e35ac02d850d09ca43f202dceb1001a3aac00180970ea253fc02d8cc0812f003475580050fba1e046978ead0ace04d475a405b801e01668c78d6a801f00140048dbb001e016400b81ab03620c2471840598a1a0a1487c400f812e021c00280091b76000c0008cc101e2003c0d88e3100b2145422a85670ade292c75a8df705e204740f0900f0a164c6c75b4059998200347558005001236ec0018ead1a86163c3a887dd0f024684065843125e2096a007ccc101e200246dd800d1d5601340018017001e350c06880c8801f005c0048dbb001a3aac02680051a06159c2698eb5026e0272006c00524c200346b5400583b635ac02d8051000a497c7554005816206ac02c84550a2a003c71880051d6a07740048dbb023e076c6b58eb30006155c8b687750efe1e3440281910b4213242728eb10956165a058c1db1ad6016c02880051d6a003c7188eb3001236ec0018001016213942748eb11d5612ac2ab859709fa12ac02880010162134c0048dbb023e000c3ff87fd1002400c3c087f522da347c29581ad1bee040c7238f951d4901660ed8d6b00b6014475980091b76000475680b50162134c27284e91d62016475540b5800a3ad47598ead001236ec0078e31023e076c6b580030356056c9308eaa80b7001475a81db1ad63acc25a8cc102c2081c07c8eb11c8e072c75684a9039200246dd80031a321c4c7558557016e483a002c1db1ad613ac28b80091b76003c718811f03b635ac7598003000202e47558005016a02cca6881ab004a33048b6872f09921dd405e85a1231900160048dbb01723aac0268517001e38c408f808903b635ac759800300020b44002802500a2016c2648a31198239d42d0865900ce12bc3f28e4706960bc415b8e9f043a0abc3db87550e8a53fc2228eb103963ab2002c0b91d56076c6b58001016206ac00280091b763acc0078e31023e000c8b6877903a21d04758818303ea05da05cc1db24c235aa02cc0592a45003e0ed8d6b1d66025400081fd1d62003c75a85170b7607c407690a705e23aac25580b903564d540d28021006a04cc05880af19f2)) (q (ReplayFast.packedGroup 6 0x185c0058e47000207ac02588831d3e016402d805d1d52019c71881a327fe2982033c4250cee447437f862080bb147c39a94a680b3002c72381eb0002220c74f80091b7604740d580591c6246d49988ea880b306ac0058e47001236ec04881bd131e35ac752804501ea0272025cead000a3abc22585011bee00340288495005e1e0c3f584bb0bd2320c3c487cf002600246dd811d00da023475b88a90d12186c34282951cea012c3a1821f00b24394718405b8016391c0f580010425016603680051d5e02340048dbb023a112c02587430432002c72381eb0a021fac25d86591906168400080591d52077c02d8213001236ec02590030ebe002c7238003035606f40a48d6b0472028a02dc42507e60f1c03894c480b30f54a57402f800a3abc7568df7001a112c2808013001236ec08e806d0016391c046800300024bc4ae092ef229a56c40e783871d6a38c475482951cea012c01784bb0fda1d1410c821d1d3e4a0c45c907107aa4a0421a85d7034a0724177402f8002024438a80050cb200ba028c0091b7604740028eaf0896140400180010fbe1f8c3f58fa309765704977914d2b6219641c38eb51c623aa40488715005f22a4292907107aa1ccc01740139bee3ab40028eaf001236ec0018cc1007e004c02c952c8027004c0048dbb198200fc0068df7023a00147578ead08961404036800b1c8e023400190f305be3adc0288eb503c24bbc8c287830f1608643f587e70976125432c88a90d12403c07d80f11d4a35ac170943e80a300042769484802700246dd8cc11bee00147578ead0a02000c02d8eaa801b00246dd8df7000a3abc75685010006003475880131d5613646b580511982016e6a1804d234201663f187e71f461d6c80592f080a3002c723801580a20212009cdf7001a3ac42698ead0016391c00a8d6b002603c40048dbb023a00147578501011a000c0008537290a3ad40f0800f201d00566fb800d1d62002c72381c91a31003626980051d5e002c723800109ae13546b58eab00ba33ec6fc87c3035638c400680fd00274454660400d83b200246dd811d1d5a002c72380051d5e00343c190350f1e15b40c882f10b4a3ad40f587190a3e3adc17c82ff1d4a0b8474f400d83b200246dd800325e1002e006805b1ad6002c03380b08017002c0068eb102020014757850303ae02340048dbb00060054824876b22e6413c0d581ad1c6201cc00680131d563ac408080051d5e002c28181d7011a00246dd8003089a01649568df680b30004006805b1ad6004c755805d015e0b44047812d272e482401c89d5078e0f5410c90811d3d00560098eab00b201cc1318eb705f200547524073801a016c6b58ead00e6463c8794073800a3abc2259047001a408c7584059801a016c6b580131d56002c758810103ae000c000879d040606ac7a54015801a016c6b580131d56017417f8e9f09e635d2009c00d00b635ac75880051d5e000c09580b0801b00540068eab0016001475780091b76004c6b584d925ce1d843af903500b204d47564013801a004c7568073231e350a009c01500260014757800b0a06075c04680010ade04d46fb8fa300d21dbc07c9155198101ce009800b03ae001475781c30f9a15b202cc013000a3abc005850303ae023403681c30ed5005600980051d5e0034755800b0a06075c04680091b7600047598557002a33040398e310122025c2d0805903da2dcc2508ead0a1e03b40d78482812f3acc04b87fd001236ec0028eaf0016003475585030aae111c00180010e8e165c40484a10fd63ab434584b8812f0014757800b100e1d1a039c11f035a169440192e51a39004e05f80091b760034755804d000a3abc00180131bee01cc66080970ade3ab46a1809e812f330475580091b76000c03fceb30aae12bc4864073802637dc0dd800105ee0bcc17c8ea91d3e3adc04991128027031c17880051d5e00347558447001236ec026800b0a06075c0468003023a4bcc8c287830fd6004c66081a71ad601fc752800f00e501fe0288219000a3abc1468e75043a3a7c1708d750592134c32c84ba80e7000417c82751d6d004e7d187570329003e36986cd019900360048dbb001a37dc9798fa30eae003c03f8cc0801f00346fb800f000a3abc00081a71ad613bc89f85370a720cfc28980cc801f002c0068df7001236ec08e80051d5e140c0eb808d0006403c97b80f90381003600680051d5e002c28181d7011a00246dd800321ce330401f80f9001e38c404881ed00263acc03985a10352423c048800105e203b42898eb7060a0bfc1948ea8802703e403380051d5e002c28181d7011a000c00080f700260bea039c56f1d5a439c660800f1c6207b404880f9001236ec01f80051d5e002c28181d7011a000c000807f211e1d4417887e901da320c28984d31d6e14dc17c86d31d49003e66080091b76001475789e9001500360048dbb035606cc68c8d6a8017001475780091b763ad40068eb3001614042828ead1d6e003c0398cc1007e4af43a887810af6066a039ceb5001a0014757800b0a023ab427c8eb121ce3aac2bd8059801236ec7598557000a3abc0018df7023a0162007ceb300020f2c66096612635002e0068eb300163adc00783cb00e63302007c00b1d6e003c75481d5001a3acc75a80051d5e02340048dbb000201cc660803f01f2) (q (ReplayFast.packedGroup 6 0x194c5c740678be2058c6d8406180c2412c0a980db2811010e1f5940308560c9c033402f9cf200ba020c1e902dd00ae1c08bd0803318641c7400b80da2e3c329800b0056118400c841d2582267c0a28b7e8057194c03885c300561c4c5da8bad16da191c61b93e30d4100ae2308713003326749e78b7c80172e3c03680710ca600ac00580190ca2191c5ca85ad176a2eb461b8b6d133a17a45be828b279d00665c786510c8e2e941b18019008253341508713175a228c61b404186c6191c52e8713176a2eb41398c3680332e3c3288647174a2e5412887130c2a1b245d685e1063a10ba005cb8f0ca22e3c036807100e617bc2698b95174a1adc30786c900160a241438ced1e223a4407d804f00fa1d4c3d18475088a111c78c92651e3d002e5c785ef0032010414e800b1d22157c09d918f1b15010665e8cff1992157c02787a90f4611d422284471a0a4994684401981f600647608e77009e01f43a987a308ea11142238ec324ca3b1200cc2f500823a6402180192a2d010602090250abd01ce5c784d30ca21854323828f052609fc14a8ba50d6e00046768eeb1e22010ca8b82f500331d443a990210f46099400c847480e300ac329864718ce575c0da85f106c60974124865102d22e543898bb51652280c2ea94148057194c0388af106aa00ac56a899c805719445ca802b00e22eb45da867b0d8e170c1dc402b805601c632385ac805719440378b95165216c41e685f1172a0944015861507720622036cb8f154a194c20e8aa280cf0d4c9d3872b24b63f0c28581d7193101769358a72809329242f5804914ee003c842865314e1016ea18843f03d61aca02cc36d0b5501460288647160a01645848fdf1b662c2402cc65300a301445848db300a21c6c584405195ce2c0c3268b05009b3954007404b815a0f3a00fc01f13bd0126a2c871a808b17cc30a402f92ee0f6200fc54b158d006e6a38728802f061c93c401582e204bc133401381520baa007c0170156194c5f29007002e003c59983c30026283432a864d0ca62f94006889904960cec62c400f802e02ac00b802914ae109400a800f17d5005632a80168027004c59980150036007c5f68717083a1bdc5f7959917cd007e0098b33003606d40228afa80372abc0148a57003e006c0248afa8037004c599802f17d6006c5f780ab0786551200dc013166622641d84015802a2fb426f8be9002a2fb40178beb00262ccc44c841d0e2e2fbc36b86db03164d0c52b867706e2509c32f4015802a2fa2009c013003622aa00fce3917d9004e00d8aaf0052295c9f380128037109400d8afb003e00bc5f583250052295c21483e10b722f9c007c00f0025007e5f6802914ae4f945f287170dee007a00dc01b1126225c0178beb064a01145f68717083a10a4a0a86cb0dee4bac1f284ff29ea55fa022c0450093419411e8012805f19545f6802f008b00a452b402fa7ca19445f2401f8c8e2f9a00dc015002f1b9c5f640158052295c9f480138ca62f92007cb33289635cc11b823d141a003c557801315f60d8c1b0854d17d1004e3018fad16e609a42e189a5027e24aa007d44b047e08ec11e82371ae6178c449889706a61bfc9828829089204843a287b7001e2bec1f19179085210ac1c88327035a052a007cc8f141a0f1c840944917d20d8498886ed063a506491a400d97ce2fbc5f5800f141a003420e8bec801f00a4a878a56801b2f9c33f86fb27364dda004c029000b1f2c329859e800735948a840018016330400680051d5e02340048dbb000600040098eab002a3ad428180e7095e12b47598eb10ade143c6fb853f023a078400786d3201e03ec752401580263aac0058cc1001a00246dd80030ace01fa009c0091b76002c660803f001a000c0098eb101fa00540098eb10016330475984b1002e003422680051d5e000c0aa890a802f002c66080131d6203f40028eaf001a098c75b8505001236ec01f800309a6005c75984b1084201ea00bc00b19823ac407e80091b7600fc0068003002b159c75a912d0269004e00680012302000400680131ad6143c269898d0a7e002c00f401389de4602005c0130016391c0048dbb0002463c6b5801703624a5c7184013801a004c1429118802700340098f7700ae043a009c00b1c8e004c00a8f8d1bed00567598eab0016391c14a8e75003600546b5401b801236ec08e8069000a3abc223804d0016391c046804500361d0c3e38783005d01160028eaf088e13640048dbb0aae01340248477023a002c7238003047605343ba80450ef901260048dbb0016391c3ec87d3008b1f1c3c0802f9a3e3ad40459116802700246dd8eb31d56155c0028eaf0006463c6b584d90b86247a006cead001a004c0178081040900be0098cc1005e350c276800b1c8e00340098cc1005e350c0e48d6b035614dc36982c1009100be0048dbb007e00147578ead000656f2009c00d0016391c0d58017039235aa006c00b1c8e00340f38001041d0036009800d001236ec6fb811d000a3abc756844b0a0201b40058e47011a00bc3c187eb0ebe320c25d85a10cb2012c75a85a51c6201440d581bd1ad6011404e80f501461d0c75282d104320a94a1f8e9e80a3002c72381e5034600847c5404b9d5a0014757844b0a0237dc0068051092a00bc3c187eb097617a432c8c830b421e243e7875f0f1e) (ReplayFast.packedGroup 6 0x543c036c01b0052023c52889cf027a1954a0b8b948037023c09e8093003a01b452886fb0786195400d8b9480db024c09e801d122203cc0368b9500e221440478a05012b19fc37d87290d8e1c9c0f183330d920c04068407180e204f2049c9eb00962e3c014950f147d023e260813c810b178c33f86fb0c3e141c95c405b80962e3a02cc64d0279015e32a813c8097194c09e402ba5a200aa011c3692009004615e802305da3b4419e824f0022064c04a805680230af401182ed049e3b4419e80910021008e04780a50152015c008c199032e012a001d2a907fe118c2e2888500060ffc90294450e121dec056809300221c4c311805b05760cb2008c701153a000c32680110caa0f0c011882f00b229f42e9906280b31c0406b80eb148d008e5b093430496037435d4011a7da4d9421982df1c5e34b432680030caa054428e80110c9a000c32a8151289a4d94219802327da0b7c88a918f118a248a011d3ed26ca10cc16f8e2f1a5a193438080030052195432981510232037c06c944d0a3a00448c78295222a3e2482a88c500460084012841707260b9c057808313a100463808653023200a455090e92ace12144d5400380221934389894900221c1c354873907fe1c4c001820b005207e41ab805880071aa46d38002802300441e18437076e00a4001820b00c20124037c71327a501863898029118d016660a80510092297c4e0401180b2018401487131292004432b406180b2195438088f5023214dc36f847d00c22a84086819f000501866408029010a159c24e8e2f06d90166329806f0ca21c4c4a480f501ae03541a3810d0416041c08a83b92b3e4d9c3848059143e01845508b9680c300a43098061053e569c1a040f5abae000a057c84f015e358c6bc40ad8e76147c39c407b80f602b2067d3a70e56142c1f58353085210ac92d8fc301fe075c06740f387860042078c10309fa031a074c6fb0cfe178c937855f0c41024e384888517a60ffc12380e5028e17740d193f70125010e0649300805700ac02140e7805609ba070c02b1309036e015813081a700ac96d40d180563fda067c02b1931033601592f6819700ac0af40c980561d0a063c02b0ee10316595899f027e0dcc7d6835106c22bca042c7010109030e39180bc8183194c49d40bd801e02f405b846b00fe24e205fc46b278902f605b802911b2164484240bb8c9a299a05cd3d70d9102de05884c11716046495f8647170902d673e8be081632e3405a8c2701621c6a05ac93f0ca630840148a6f01620d945f140b1a8222f8a057c84f0f820b5c740409b82fe03cc0d981d7207902668f081112cc1024e0d281a3004202c2044ce7d0dc24dc2043c0290091020e0a1800e80af492415e836b07ba104c02540339e8a0af41c1402b80562274922800e805700ac01480330b82209a019c8d9277a20ca015c0290b8202240438049036e211a00ad2010135004632a859f0caa004455480570caa00543288aa9069210940d585c3006611f43d58f0d1a7a1ab41204015a7e20ff41fd92411552045410791af0ca214cc142847d19021eac7868d7b04810046041801500561eb432a8349088210ec1f081e9225e1b5433b8157073e0042041c6550056015e0ab82db002100ae32a802a80670a5414482850f56463c890402ba48208249f88c7f002a0d24015882f06fe0fdc3c286d511724374338402ba7e210049208209002a31fc0d5864b0cb20d2421282850f5607247748d89038e06fc3d98ed3012621ec1f7869d076612440574015869210943618655005649047b48015070e4fc43d5859f05223ba4674839d07420e8c000829f215e3b4c1128396802b00cc417802b24823da4325865106923ea486782850522079c00a90eb04a61b041a640338caa00ac9208f690066167c1484033a7e208243258651069200cc00a83950b862a243c294a721fa10b2019c1f302e200540198021216a4bd2015d241069204347dc8295231e52cc0868f8900460b34012930720aa020c32a865100ae2b8c1448349099600ac3898099016a275c5058a2107e211a46e340b5909e088409f8a3c8133272c4b195db130500ae8c794b3069210940d590fd0055020e32a8057052a463c0cf82890692109404180990356167c3d59120813303a4aca408381b20d2421c85290f09015e8c7819f05120a543258651069202dc011802500ae020c30080b501d603a420380b90d9a146428f9241004207e404c907d0b8254e204cd18f00ae2314a598349084a02640d5802b8b3e00aa05cd3f10692000405c839d29161eac23d40b98e2203ac0cf8a850daa3dbc126858a816b0a548c794b3069202dc01182cd0106067c14480b5017210045af40b988720c6c1d240b58c9602d49f840998e26026205bc19f1f12035406c810d121d02d620294a6803719fc00d40b38126025406e80df1a9d01660148058816326541ba83dc813302644d140af8bfa17c42ff8039209a195a055c0c31291029e20a86111489028ea5a85c1034102861288e3a80f70d1ca18400380f61c244cc80030d6229f2015d4d1118a00ac890409f81ae422204dc3df05520f7204cc92714aa2f2452f8af8812f00a453a408d9b0a0f62045c49920b10216634962c8103234404c89ee80ff050c9e2407d986a30ca03dc0d901be1abc001407380520f12038d50f00db)))) (q (q (ReplayFast.packedGroup 6 0x8dc05f80930ca2045406a932f001d046615e80bf0ca204b408a40bf8016170c0148651022a01240078119017d04b60808e730125033e86f800a80330fac37e9305019e0d4c00c872882574dbc090c6470221047e03f811282331c4c4d641158e2630ba089c7131291007e389801e81571c4c05541118e2630da087c71307e1041e38995c680eb1c4c03a41058e260ee2080c713048103fe3898c1881f71c4c5a540f78e262d6a07ac713178503ce3898aac81e31c4c50540e98e26295206fc713166103763898bda81ab1c4c5e840d38e262702068c713148103363898a92818f1c4c50740c58e26286a061c713188103063898abe817b1c4c5ae40bb8e26319205cc71317b902de3898c44816b1c4c4ef40b18e262b42056c713180d024e3898c3c80970f549d9401b8036012a047c3630de102161da82a680db119c005405d9e1e3c242d28e4080431704006401d8b7e00360428653010a0074006805d001601b401085272b1501b600e800d00da023c5a1406d803a003459e80850126193459f401d810a3204056806d0b1a0074005804928da003a056c92900da134c0428c810016119c1e182850ca611f403684d3001614dc7858527182501b603680ac815f2a8400540ad810a32042c6800b176e42143298bc6812750a405e405d8caa2d0a006c029001a01740498a6480bb00a40068085018602c432a8a6b00ba19fc05d405d801a021405d80c301621bec130800d00ba28cc042865514d60eec06180b126de0214382800d07c20f9c9a38a3a80bb00a4006808f14d6030c058805d146a274a02ec029001a023c53580c301620fac37e805d005200340568a3b011e29ac16880c301621bf432c92d1102902b606180b1070e109403680ad015e1bb491a8677274d02be15e83d91c52088c18c8640815b00a4006808f14d6030c058937514e500360068021015a003c03f846d0b862f12006c08501820034a2d88ce801b0084168800d0b862482006c8cf09a60034057893c801b003405a8084815f02bc49040b58162030c06040af92524f54056400d804202bc4758837010a1954153800d00a102be0079237127102b660680938ca60212047c65501090226a12860880e3228c15080b880db170c010406ba8ce002a01ac46b0015005e4d380172bbd00ae04980ce8043021432a8029009200840288355136239f45ef4021806a397c0108c1300e22cec0148049005602f2010c021156900d60148035004235ec55c8a6d06a602d201ac02112f200d471c89ba806b00844bc802912ce01c44c489b9005602f403640218e26022401089bb0e0a023c1b18c7a8043022438989bb182601ac05883e1004226dc33d87290df619344da402187c202240388989182601ac0108ca512bd0086206840b07c201c442280b106c649242d38f5d004200d41ac936f13690226609806b016201c438983630112021c0578b4510e227b405683e10816103405b8b412492169c7ae8021006a0d649b78b3e816f19ec39486db1cfa003a057c71306c6305438280af18261c4c03580891422227c03880b106c60f84205840d016e304492485a71eba008401a835926de303a05bc89b0cf610aca11842903fe07ec190872d0a06034a056c36307b64e5c38280ac815f0f6c9cb80ad87760ea2044c0b1005201240388c1528b60224a0b942d181902562c6935c80d71c4c0358c14811f0eec4dd40898ca62cf2038c071010b1c4c60a4071801632042c68029009226c4007950b08d6397a036c653136501ae0618e5e80b704447c24059801e4dac024405782220a5a00dc01b0d0a19e462a404b988e0d0c624401b8812313a006c3e70779002e02c8b910036002c02586fb001a023c30b813d0caa4ddc5d2939a80170034047861700ae2e545d2805b0542228c005804b001a2a7c9688b2480b7006c047800d0c2e2e945ca813d0ca62e3c93793d90d91002e025800d00ae2e5402d806b164a51c45768363011e003430b8ba500961bec39483e1011e003430b8ba5027a1c141c3804b0df60eec0058261074d01ae02d808f001a185c02b8ba5172a0e1c02586fb0bd2197c393872905fa078c00583331b5a50a4364806b264a4004078405b811e003430b8057174a00a402586fb14e6095c2ca87288097023c0258aa50dfe016c0068baf0bd200a4528930516fe15142e080b680b7023c02d802914a1016e047804b154a267c414813f1221012e047838700522944005808f001a2ebc00d813d0caa15345ca400d801a023c02d804b171e006c9378d73046e01b42e1827880db00a452880c51221016e006808f027a32042c6804b00b601b44cf85c1016e2dfc13c8e0080db012c5c7800d011e016c1b7801d14a24f445bf405b803a294409e8c810b1a170c2df899f016e23845bf400d80b6003402b8b950cfe1bec00d8029147e4b443948a2d07c20f042ca405b80ae016c5ca867f0df6006c168926f28521ca4393823b03c60ccc364806b06020254078802b20020992006c05b00ae023c30b800d00da2d8a006c01d009204f4640858d0b86264c044800c80db185c480800c8037012c5c7808f00da006ca878a0480372e3c038885100da006c09e80930caa2e54042867f0d924dbc647832701d20fb480080c681271bec2f19305274e20a41f5924b0856500c090868f0d1a05cc0664071971e) (q (ReplayFast.packedGroup 6 0x3732004c02900e601ec0a68dcd00a602141178ee7231e361c8e080ef01b25574094854f02364ebc708806905120a540048fa100023a347858f13043642fc17a8047088a051c065804280f700a403d80271b99021601480731cba3c840bd81811c22373403dc1252ab901ce039807585120002039c01723d63844aad81e91e0251dc08691ef1496390c09181cf00e63374746407387164324b2c40718006163438f80f11296050472c406f8006194c0078c31006a000c3268d73187101ae00b85d880430eec00140178042021c00b800e80430084030c02900b1012e0a28dc880430084001800f0b8600d4036865317950086001800f1902427401040458ade02ba01cc653000500ce643813f1b9100be29b85c32159009e0418048802f000c04a8c80802b1934001c003010d004601a8c8c8007044c00780150006004200ac0270226003c0a1935d246e531c00a80d3002e0ce407d4027822600440074023827e44c46e4401f8a6e134c60d811701d60d3c16881c48033053c6e340158006005402680c2802b1b0c00a8019015601c200cc1b500c201bc0434015810e043c06380330225004e7858ce702823c4a008c82d00a1000e00a80fb0042003c00180130022151400f80b10032025a00fc027005e191c02240038026000c01780bd01760c942e1806b0171004e32880268023000c1b1801f07b60f84017802700224f8401c8ca5017610ac0fc871100261bac2f88de480270d8c00f83db07c200440018013004e520412e86470492044430a8df529c2024c01183be807302f409580f6803f00e41b1825d003d00e601385f100e5007e2e18199030e0d8c010800f0022000c0098027005e01cc3288039036a514c91484b5232a491c025867700ea505400f8a7480eb009c25a92470cee003c32881b501a203dc06f86c709aa047a039c01101c9009e0148027001d01c607d92eb0185009e08a802f004e012201cc039058a43bc3398519203d0116a0b8110806704ec9ae402f80220312013c23d06ee050c089401f86c6008400881ab07b60f640c382a1003e045411e808906fa3f4c236847108ca0c8c91482dd01ca140c04e865921c5007e010801f0ca2047c03685c301b9007e1b18325194a0f841ed83d9030e0a84914837d096a045432381112892024c83a9246802b06d4043800f018248dc0894013804e46bc05980e480070084008804d01ca00cc25a80150dda000c038866c8007004407284b50dda19b43578709002650dc2e180030bba0c5a00ac045003e00542e18002802b00440728033096a0054026802f00e319dc038402f822200a4923802e80e3030c062941501f5011601984b500220054088802901ca4654017c0450229007e008802f002a1c2400980e5009a54ec038834f1f0604242e18073039a0a8400f407380220394162802f0e12061c9408bcc803f007c57a813080e3287473c8709002203941ff807b26890116062950f009100ce008802f0b52171c38494370e6e19dc06280fb009a5054061401f822201340148115020e4e3405a801f01623d4c0664015802200a4072804d0c8e2d442e18014805f15140074015822a12d4082810101d2182a009d4210206061c9e385c71fa6003a008c5c30022011408a80751ce5004600980110125004e01080bf0186170c05b8045022a004c049867b27220352009c045022a1b0c00982bd249202cc1ee86ed06ba0d8c01981530091004e0488187032e0664039833b0b8603540388093057a0aac0978ed1287a004c1228f450ce600cc3e18455026e00bc21c8015259d01ce04385c301aa011408a818702a601c4042809280e351ac00740458c8e00840228651277e024c2e1811101fe210c2f480b90df6197c15080f500e215141f093f90dc501c67f380b8808b0114010870900e250da022c02100e24f1c03982510ca2008403880a10b8600a402493bf0126023405282ef015202b430a8045068a04cc0cc80d6815b19440108071014209449df80290126012404680a50e120ba42e180ad2256113c1eb80d78a6e0482056c6510042028412893bf0052024c024808d014a0bbc05492aa814b036407585c3063a191c088815501e60d4c432854501e902361288651004201c405093bf011a0294177831d01ae191c54783e10d7602b450e40a5804201c4128808d277e170c09a86510142029429e80ed032e0486082814b1e35035e21480fa811b035ca9d841105d2023418680ad8dd21cf2038c1210ca2171c9df809300e212dc6b4929f015901c69df80930ca2170c06e867900e1055653e88430cee19e4a0d80f680e3170c32880dd0c8e0944038811082a702dc07d802b0181054678881411e3104b60968336829f321c0a08dc8829b38440b98e5c82973c8c2d28e4281d3137407441498e22023a005c4b30015051e245800a828b127c00541418946002a09fc4a7001504f6256800a8277164400541378b42177a09ac5a1099904ce2d084ce801b16f40064103833a0032051c1ef0145039e08180e6802b49d400a408598e60212098c5f12865039e27f80e6825f02441fa412d8c060cd2083c111022a041c6b94119806a35ca026c6550ca2192c0058111009a0452078ce5b0e3e39aa040cb4710820202074c0e9047a03c205fc11927b602fc08c812d0ca204546a481110bc608dc03a8608825b) (ReplayFast.packedGroup 6 0x4f4004800302164acc0e6882b1179004e000807b000a0134008819f00b600240098c69051215bc00b83a508aa038c27180270a91004e14a829b231e01d4002805b001200640a28012803300cc7448ee30356007a009c011070e3b94745843d1b05000600280110052004c02d800900020064aae828902b900660258dc680030a5414d918f0052010c1448000802701ec002804d002201cc0098019190e371c3c985630ace005c09e808f2902374491c84550012372c05185371b420072009c029275e005c01c8012802f001403d80b10c56159c8a840138052055c0268022800f176c28991508003001c000400b8052055c02380b2800b00540028295001600a40098c8700b2002c0088013190e013403d8387002e15bc2b39265192633ac6728069023a07840b58503206a006c862802f013e117466a8cab01b633b200dc00b002201ec0028013012a005c03985630452006c6708387190e15bc649811d0ace33ac0f0816b0f061fac9328ce5009a002469986590d6e01b200dc44d00c6467405393fa802f001403880af0b860b02009c011000a002c1c3802902ae4ebc650805f035600b4a40816d0a9e049c4f28975002e49446498ca303ee014c1e38acc800b006c009804d00f600a40128157000a00dc05740278052009a012c00b0036321c009804d00720184011c5c30155006e014801105120574aae8001231e0a6c01c8007003611f42e1806080370044144800100520574aae829b0072004c026801b004a3b940118ee2804b06ac00f8e8b1d12008e0a280370011007e17a918f00220e1c96b87a90ebe43c46c18d81028a582c00480571b15001e00883871b86001c21e8db8803701840358dc7012600d40074013802601ec2b780112a120a2400bc07b08b2478400480110ade44d4a8486ed0ace01340058c9319d633b4036806903c2019c00b8ce1092e00a4a518cf3055a321a00bc01f01ce0a0c66a401380f6158c00580110292006c00b80131971006e03d85670ade004428e808b074a0a240058ceb19da337c392806e802701ec2b18011029249942b3856f009a002c1c380291eea004c24e8443002e33846498ceb190e013c03481e1023a05ac3c180c9043608740008ccd162608aa00bc07b093a009401480131eea49942b3804d231e3e2404c84f50cce0234004854900de01240418dc4801701340088073002e01ec01191e108ae0d8c01493af0a1e148c2b7848900ee1634862802f0a6e027c29f92b309a6117408588d900a24c4c01c9065046e002c00d80b4804701ec00b856f0052002409e80231c1a00f40268549243a05d404480131b8d00f62e180338052055c02c8dc6804701ec004813d002e15bc7ba808900aa00e40548d731281005e03b807b0052005c01f8023001202bc00280328047013401e803f0a6e13b403b801922fa02e200bc0770052008c09f8009002e01040bf80bb0032055c038c5c3017d015603b807b005200149594041808201dc03d80bb00e1005e03d8023027e0024020814100ee00a40268537013e134c22e809b00f21d443a987810ebe021c056801700e2398427780551ab236ac04e81ab0559005e03d8023028204fc0048041009a14dc04d80790ea61d7c3a88781010e02b42b5809f08ba02f40a88f0f03ae02dc07080171dc502f6011813f001202ee02684ed0a6d02b6269807b005237a4706800509de366c9738d36813701dc03d90db01f213bc038408780ee01ec0088387005257046cc816700e236ac08d94a2804700441c3807b010e15ac70780230082396c07c8d9902f244b2011c0111c1e01dc03d83870052002405780fd000a372401195c8810f00e4008937f1e2e01dc01480bb0082396c0438f07017e026c05c8a2f017a006204dc0770052026c056814e817f013429b40bd9e0e026c0bf80b909e204b2043c0411cb600a43e5847d09de372404d8d82808300440208086817701dc01480af0f9611f46e485c300b102e66c081411b0502de0a09010816b362c12181c480db01b4676407d9ae6011c01487af00f902ce0498fb4812f01ec057802f00e1004601c801080fb025c6d5401180f616340148049001e004403e8941004e20a2058cc69093902b62e1815680b7013402d805722a102ae29b80ce8153163449780111299029601a807e81430464007407d80222aea036c06f00fa19fc61d401f80da003a00bc017003d020600b8080812f005c2aa408b802e0952001c0170116000a033c0670005025600b94d48127005c5a3409194b6000a046c01714f5022600b9476810f005c82c40859d06000a03dc487000501ce382800280a7005c20f4047802e0842022c017120900ee00b8a908037006c01a845a8013000c2438017008e08440018653007600240228f0a8077011c0298dcd222a339c01f8003222a339c0d580090ca611f426981c90076361a023c0031cba014c6e680290012011c49580731e1600d432988da80e7118400180170ca619345a38d730aa9011e0238f0b000600242e186530259014e0018029000a3c2c004865302ae01162e1812c8087000c8e0864d01b2004e9d7849c801300a40228e5d002600247b483408027004c790813b001d004e02180090ade004c023c03919e50116014800919ce06140bf8b751e42373402a80448087005c014800919ce08440ab8e5d02fe))) (q (ReplayFast.packedGroup 3 0x409c80130006025c05781f90a6e027c0038c1b0a7e042c2118009001a0f8420783a12566236402880170766061ca8640178022001400081390026013400180af0a6e027c0038c1b0a7e042c2118009001a103c014809703f20e84959805111b209fc051803905de0734040400d800a0134008807300f648e4902856b0ac218b413f83a9045a1aec032836706c60bbc1cc4009800a0044004809107490026002801102ba0e340268013000602bc003853f0216025c0fc8001027200a405181cd00b1000e0098001027201ec002801100e61e4c634856f0ac6159c00b808f290248e4018845501c6028c006805d0aa6) (q (ReplayFast.packedGroup 2 0x2b0a000c049000a00d4000807f11e10006003800100560122003c049000a31340528952800300540078001000a0124042803b246e0112002c00701420124007946f0009001e007813b0232001601c894080033e5c00040038042000601c8001002a00a43e5847d08c2170c03e800a8003001402680110052) (ReplayFast.packedGroup 1 0xa401c8015001e00140008c290e460014024803500fe2512000c00300920014000894d246e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37021 : (runProg 6 (evenMask 217) (s37021,get4 s37021 0) p37021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h76 h84 h94 h100 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3727,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z779,(R Z5255 u100 100),Z779,Z779⟩,⟨Z1584,(R Z5783 u106 106),Z1584,Z1584⟩,⟨Z2556,Z7241,Z2556,Z2556⟩⟩,⟨⟨(R Z166 u20 20),(R (R (R Z4485 u48 48) u100 100) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1001 84),(R (R Z5424 u48 48) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1761 u100 100),Z6732,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2832,(R Z7512 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z343 7),(R Z4825 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R Z5550 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z6864,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),(R Z7736 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z559,(R Z4967 u100 100),Z559,Z559⟩,⟨(R Z1338 u122 122),(R (R (R Z5680 u48 48) u100 100) u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u107 Z2236 107),(R Z6993 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z3895 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z5301,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1604,Z5827,Z1604,Z1604⟩,⟨(R (R Z2635 u52 52) u179 179),Z7298,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z271,Z4644,Z271,Z271⟩,⟨Z1023,(R Z5451 u100 100),Z1023,Z1023⟩,⟨Z1820,Z6768,Z1820,Z1820⟩,⟨Z2856,Z7572,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z396 1),(R Z4851 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1191,(R Z5592 u100 100),Z1191,Z1191⟩,⟨Z2024,Z6894,Z2024,Z2024⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7759 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z646,Z5006,Z646,Z646⟩,⟨Z1384,(R Z5697 u100 100),Z1384,Z1384⟩,⟨Z2295,(R Z7058 u28 28),Z2295,Z2295⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4060,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z5350,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5850 u48 48) u112 112),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2665,(R Z7354 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),(R Z4746 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1062,(R (R Z5493 u48 48) u112 112),Z1062,Z1062⟩,⟨Z1903,(R Z6808 u28 28),Z1903,Z1903⟩,⟨Z2877,Z7611,Z2877,Z2877⟩⟩,⟨⟨Z453,(R (R (R Z4883 u48 48) u76 76) u112 112),Z453,Z453⟩,⟨Z1222,Z5628,Z1222,Z1222⟩,⟨(R (R Z2082 u100 100) u112 112),Z6916,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3318,Z7793,Z3318,Z3318⟩⟩,⟨⟨Z683,(R (R Z5040 u48 48) u112 112),Z683,Z683⟩,⟨(R u84 Z1435 84),(R Z5714 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7113,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4320,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z5381 u106 106),Z917,Z917⟩,⟨Z1712,Z5869,Z1712,Z1712⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7452 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4797 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R Z5521 u100 100),Z1105,Z1105⟩,⟨Z1951,(R Z6840 u28 28),Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z7678,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z499,(R (R Z4930 u48 48) u112 112),Z499,Z499⟩,⟨(R u121 Z1271 121),(R Z5655 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2216 107),Z6942,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3375⟩,⟨⟨(R u7 Z723 7),Z5221,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,(R Z5766 u106 106),Z1553,Z1553⟩,⟨Z2507,Z7177,Z2507,Z2507⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,(R (R Z5261 u48 48) u112 112),Z787,Z787⟩,⟨Z1589,(R Z5787 u106 106),Z1589,Z1589⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7247,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4492 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5431 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1765,Z6744,Z1765,Z1765⟩,⟨Z2838,(R Z7523 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z363 71),(R Z4837 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R Z5570 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z6873,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7742 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z609,Z4983,Z609,Z609⟩,⟨Z1352,(R Z5684 u100 100),Z1352,Z1352⟩,⟨(R u107 Z2240 107),(R Z6997 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3976 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5310,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5838 u48 48) u112 112),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2644 116),Z7309,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z290,(R (R Z4660 u48 48) u112 112),Z290,Z290⟩,⟨Z1038,(R (R Z5457 u48 48) u112 112),Z1038,Z1038⟩,⟨Z1827,Z6774,Z1827,Z1827⟩,⟨Z2862,(R Z7588 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4860 u76 76) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R Z5596 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2046,Z6898,Z2046,Z2046⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7765 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z651,(R Z5016 u106 106),Z651,Z651⟩,⟨Z1390,(R Z5701 u100 100),Z1390,Z1390⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7070,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4096 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5356 u48 48) u100 100) u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1668 1),Z5854,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2697 116),Z7418,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4750 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1072,Z5498,Z1072,Z1072⟩,⟨Z1919,Z6817,Z1919,Z1919⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7633 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z461,(R (R (R Z4887 u48 48) u76 76) u112 112),Z461,Z461⟩,⟨(R u84 Z1226 84),(R (R Z5633 u48 48) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2102 57),(R Z6922 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3323,Z7814,Z3323,Z3323⟩⟩,⟨⟨(R u110 Z693 110),Z5051,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1461,Z5730,Z1461,Z1461⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z7130 u28 28),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4364,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),Z5393,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1724,Z6714,Z1724,Z1724⟩,⟨Z2761,Z7464,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4801 u76 76) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5526 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1957,(R Z6844 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R Z7693 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4946,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1279 121),(R Z5659 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2221 107),Z6959,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3382⟩,⟨⟨(R u71 Z739 71),Z5234,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1558,Z1558⟩,⟨(R u57 Z2518 57),(R Z7192 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R (R Z5285 u48 48) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1594,(R (R Z5819 u48 48) u112 112),Z1594,Z1594⟩,⟨Z2596,(R Z7252 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4548,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1010 84),Z5438,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1789 u43 43),Z6753,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2848,(R Z7530 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z4842 u48 48) u76 76) u100 100) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z5576,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),Z6886,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7747 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z621,(R Z4994 u100 100),Z621,Z621⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z5688 u48 48) u100 100) u112 112),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2257,Z7005,Z2257,Z2257⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3997 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z5317 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,(R (R Z5842 u48 48) u112 112),Z1637,Z1637⟩,⟨(R u116 Z2649 116),(R Z7322 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z295,(R (R Z4668 u48 48) u112 112),Z295,Z295⟩,⟨Z1047,(R Z5471 u106 106),Z1047,Z1047⟩,⟨Z1836,Z6788,Z1836,Z1836⟩,⟨Z2866,(R Z7592 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4864 u76 76) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,Z5606,Z1210,Z1210⟩,⟨(R Z2055 u48 48),Z6904,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3255,Z7772,Z3255,Z3255⟩⟩,⟨⟨Z657,(R (R Z5029 u48 48) u112 112),Z657,Z657⟩,⟨Z1421,(R Z5705 u100 100),Z1421,Z1421⟩,⟨(R u110 Z2323 110),Z7075,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4205 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R Z5362 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1694 65),Z5858,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7438,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z5506,Z1076,Z1076⟩,⟨Z1923,Z6823,Z1923,Z1923⟩,⟨Z2914,(R Z7647 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z483,(R Z4892 u76 76),Z483,Z483⟩,⟨Z1235,Z5642,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6926,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨(R u7 Z707 7),Z5197,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,(R (R Z5736 u48 48) u112 112),Z1484,Z1484⟩,⟨(R Z2427 u43 43),(R Z7134 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4440,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5397 u48 48) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1732,Z6719,Z1732,Z1732⟩,⟨(R (R Z2769 u118 118) u125 125),Z7483,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4808 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5530 u100 100),Z1129,Z1129⟩,⟨(R u110 Z1965 110),Z6849,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7707,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),Z4951,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5664 u100 100) u106 106),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2225 107),(R Z6972 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3388⟩,⟨⟨(R u71 Z746 71),Z5245,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1574,(R Z5774 u106 106),Z1574,Z1574⟩,⟨(R u121 Z2538 121),Z7209,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R Z5294 u48 48) u112 112),Z811,Z811⟩,⟨Z1600,Z5823,Z1600,Z1600⟩,⟨Z2626,Z7274,Z2626,Z2626⟩⟩,⟨⟨Z267,(R (R (R Z4564 u48 48) u106 106) u112 112),Z267,Z267⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u107 Z1805 107),Z6764,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2852,Z7545,Z2852,Z2852⟩⟩,⟨⟨Z386,(R (R Z4846 u76 76) u100 100),Z386,Z386⟩,⟨(R u71 Z1175 71),(R Z5587 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z6890,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7753 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z631,(R Z4998 u100 100),Z631,Z631⟩,⟨Z1373,(R (R (R Z5692 u48 48) u100 100) u112 112),Z1373,Z1373⟩,⟨(R Z2266 u43 43),Z7030,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4022 u48 48) u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z869,(R Z5328 u100 100),Z869,Z869⟩,⟨(R Z1653 u94 94),(R (R Z5846 u48 48) u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2656,Z7342,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4739 u76 76) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1054,Z5486,Z1054,Z1054⟩,⟨Z1893,(R Z6796 u28 28),Z1893,Z1893⟩,⟨Z2873,Z7597,Z2873,Z2873⟩⟩,⟨⟨Z440,(R (R (R Z4876 u48 48) u76 76) u112 112),Z440,Z440⟩,⟨Z1217,(R Z5616 u106 106),Z1217,Z1217⟩,⟨(R (R Z2078 u100 100) u112 112),Z6910,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7781,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5033,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1427,(R (R (R Z5710 u48 48) u106 106) u112 112),Z1427,Z1427⟩,⟨Z2334,(R Z7085 u28 28),Z2334,Z2334⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4265 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R Z5376 u106 106),Z908,Z908⟩,⟨(R u65 Z1701 65),Z5863,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,(R Z7445 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4792 u48 48) u76 76) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R (R Z5514 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1931,Z6834,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z7655,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4901 u76 76),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u57 Z1248 57),Z5648,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6936 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3357⟩,⟨⟨(R u7 Z716 7),Z5208,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5748,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2443,Z7163,Z2443,Z2443⟩,Z3639⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4472 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,(R (R Z5402 u48 48) u112 112),Z969,Z969⟩,⟨Z1744,Z6727,Z1744,Z1744⟩,⟨Z2826,(R Z7502 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4814 u76 76) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5540,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z6856,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7726,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z551,Z4958,Z551,Z551⟩,⟨Z1317,(R (R Z5668 u100 100) u106 106),Z1317,Z1317⟩,⟨(R u107 Z2232 107),(R Z6982 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3415⟩,⟨⟨Z758,(R Z5250 u100 100),Z758,Z758⟩,⟨Z1580,(R Z5779 u106 106),Z1580,Z1580⟩,⟨(R u121 Z2547 121),Z7222,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u48 48),(R Z5256 u100 100),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1585,(R Z5784 u106 106),Z1585,Z1585⟩,⟨Z2560,Z7242,Z2560,Z2560⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5425,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6733,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2834,Z7513,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4831 u48 48) u76 76) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R (R Z5566 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z6865,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7737 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z561,Z4977,Z561,Z561⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5681 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u107 Z2237 107),(R Z6994 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3898,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5303,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1605,Z5832,Z1605,Z1605⟩,⟨(R u116 Z2640 116),Z7299,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z272,(R (R Z4649 u48 48) u112 112),Z272,Z272⟩,⟨Z1024,(R Z5452 u100 100),Z1024,Z1024⟩,⟨Z1822,(R Z6769 u28 28),Z1822,Z1822⟩,⟨Z2858,Z7577,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4852 u48 48) u76 76) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,(R Z5593 u100 100),Z1196,Z1196⟩,⟨Z2030,Z6895,Z2030,Z2030⟩,⟨Z3211,(R Z7760 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z647,Z5010,Z647,Z647⟩,⟨Z1386,(R Z5698 u100 100),Z1386,Z1386⟩,⟨Z2308,Z7059,Z2308,Z2308⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4084 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R Z5352 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1659,(R (R Z5851 u48 48) u112 112),Z1659,Z1659⟩,⟨(R u116 Z2693 116),(R Z7357 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4747 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1064,Z5494,Z1064,Z1064⟩,⟨Z1905,Z6810,Z1905,Z1905⟩,⟨Z2878,Z7617,Z2878,Z2878⟩⟩,⟨⟨Z456,(R (R (R Z4884 u48 48) u76 76) u112 112),Z456,Z456⟩,⟨Z1223,Z5629,Z1223,Z1223⟩,⟨Z2083,Z6918,Z2083,Z2083⟩,⟨Z3319,Z7798,Z3319,Z3319⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z5041 u48 48) u112 112),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u84 Z1438 84),(R Z5715 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7118 u28 28),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4332 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,(R (R Z5390 u48 48) u112 112),Z935,Z935⟩,⟨Z1718,Z5871,Z1718,Z1718⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7456,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4798 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R (R Z5522 u100 100) u106 106),Z1108,Z1108⟩,⟨(R u110 Z1952 110),(R Z6841 u28 28),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7689 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z514,Z4935,Z514,Z514⟩,⟨(R u121 Z1274 121),(R (R (R Z5656 u48 48) u100 100) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2217 107),(R Z6949 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3376⟩,⟨⟨(R u7 Z725 7),Z5222,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,(R Z5767 u106 106),Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z7182,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z798,Z5266,Z798,Z798⟩,⟨Z1590,(R Z5788 u106 106),Z1590,Z1590⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7248 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4496 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5433 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1771,Z6750,Z1771,Z1771⟩,⟨Z2839,(R Z7524 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4838 u76 76) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R (R Z5571 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z6874,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),(R Z7743 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z615,Z4989,Z615,Z615⟩,⟨Z1358,(R Z5685 u100 100),Z1358,Z1358⟩,⟨(R u107 Z2241 107),(R Z7000 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3984 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5312,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5839 u48 48) u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2645 116),Z7316,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z292,(R (R Z4665 u48 48) u112 112),Z292,Z292⟩,⟨Z1041,Z5458,Z1041,Z1041⟩,⟨Z1829,(R Z6783 u28 28),Z1829,Z1829⟩,⟨Z2863,(R Z7589 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4861 u48 48) u76 76) u106 106) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R Z5597 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2052 u48 48),Z6900,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7769,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z652,(R Z5018 u106 106),Z652,Z652⟩,⟨Z1391,(R Z5702 u100 100),Z1391,Z1391⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7072 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,(R Z5358 u100 100),Z899,Z899⟩,⟨(R u1 Z1672 1),Z5855,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7423,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4772 u76 76) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1073,Z5501,Z1073,Z1073⟩,⟨Z1920,Z6818,Z1920,Z1920⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7634,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z462,(R (R (R Z4888 u48 48) u76 76) u112 112),Z462,Z462⟩,⟨(R u84 Z1227 84),(R (R Z5636 u48 48) u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6923,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3325,Z7823,Z3325,Z3325⟩⟩,⟨⟨(R u110 Z696 110),Z5052,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5732 u48 48) u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2424 u43 43) u48 48),(R Z7131 u28 28),(R (R Z2424 u43 43) u48 48),(R (R Z2424 u43 43) u48 48)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4368,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),Z5394,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1726,Z6715,Z1726,Z1726⟩,⟨Z2764,Z7470,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),(R Z4805 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5527 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u110 Z1959 110),(R Z6845 u28 28),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z2961 121),(R Z7696 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4947,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1280 121),(R Z5660 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2222 107),(R Z6961 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3384⟩,⟨⟨(R u71 Z740 71),(R Z5235 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1560,(R (R (R Z5771 u48 48) u106 106) u112 112),Z1560,Z1560⟩,⟨(R u57 Z2524 57),Z7198,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3822,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z808 u112 112),Z5286,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1595,(R (R Z5820 u48 48) u112 112),Z1595,Z1595⟩,⟨(R u116 Z2602 116),(R Z7253 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4561 u48 48) u106 106) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5441,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1790 u43 43),(R Z6754 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2849,Z7534,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4843 u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z5580,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z6887,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z7749 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z624,(R (R (R Z4995 u48 48) u100 100) u112 112),Z624,Z624⟩,⟨Z1369,(R (R (R Z5689 u48 48) u100 100) u112 112),Z1369,Z1369⟩,⟨Z2258,Z7012,Z2258,Z2258⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4011 u76 76) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z5319,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,(R (R Z5843 u48 48) u112 112),Z1638,Z1638⟩,⟨Z2651,Z7332,Z2651,Z2651⟩⟩,⟨⟨Z296,Z4716,Z296,Z296⟩,⟨Z1049,(R Z5472 u106 106),Z1049,Z1049⟩,⟨(R (R Z1839 u52 52) u164 164),Z6789,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨Z2868,(R Z7593 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4865 u76 76) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R (R (R Z5610 u48 48) u106 106) u112 112),Z1212,Z1212⟩,⟨Z2059,Z6905,Z2059,Z2059⟩,⟨Z3256,Z7775,Z3256,Z3256⟩⟩,⟨⟨Z663,Z5030,Z663,Z663⟩,⟨(R u84 Z1422 84),(R Z5706 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u110 Z2325 110),Z7078,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4216 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R (R Z5366 u48 48) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1695 65),Z5859,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7440,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4778 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5508,Z1077,Z1077⟩,⟨Z1924,Z6824,Z1924,Z1924⟩,⟨(R u116 Z2923 116),(R Z7648 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4897 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1239 57),Z5643,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6928,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨(R u7 Z710 7),Z5200,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1485,(R (R Z5737 u48 48) u112 112),Z1485,Z1485⟩,⟨(R u107 Z2439 107),(R Z7136 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4464,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5399 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1734,Z6720,Z1734,Z1734⟩,⟨(R (R Z2770 u118 118) u125 125),Z7489,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4811 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5531 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 Z1968 110),Z6851,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3018,Z7708,Z3018,Z3018⟩⟩,⟨⟨Z547,Z4952,Z547,Z547⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z5665 u48 48) u100 100) u106 106) u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2226 107),Z6973,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3390⟩,⟨⟨(R u71 Z748 71),Z5246,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1577,(R Z5776 u106 106),Z1577,Z1577⟩,⟨(R u121 Z2541 121),Z7211,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z5296 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1601,Z5824,Z1601,Z1601⟩,⟨Z2630,Z7283,Z2630,Z2630⟩⟩,⟨⟨Z268,(R (R Z4621 u48 48) u112 112),Z268,Z268⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5448 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u107 Z1808 107),Z6765,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2853,Z7557,Z2853,Z2853⟩⟩,⟨⟨Z387,(R (R Z4847 u76 76) u100 100),Z387,Z387⟩,⟨Z1177,(R (R Z5588 u100 100) u106 106),Z1177,Z1177⟩,⟨(R u71 Z2021 71),(R Z6891 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7754 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z632,(R Z4999 u100 100),Z632,Z632⟩,⟨Z1375,(R Z5693 u100 100),Z1375,Z1375⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z7043 u28 28),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,Z3470⟩⟩,⟨⟨⟨Z35,(R (R (R Z4024 u48 48) u76 76) u112 112),Z35,Z35⟩,⟨Z873,Z5332,Z873,Z873⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5847 u48 48) u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2657,Z7347,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4741 u76 76) u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1056,(R (R Z5488 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1894,Z6802,Z1894,Z1894⟩,⟨Z2874,Z7601,Z2874,Z2874⟩⟩,⟨⟨Z446,(R Z4877 u76 76),Z446,Z446⟩,⟨(R u84 Z1219 84),(R (R Z5625 u48 48) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2079 u100 100),Z6911,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7787,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z679,Z5034,Z679,Z679⟩,⟨(R u84 Z1429 84),(R Z5711 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,(R Z7097 u28 28),Z2336,Z2336⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4272,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R Z5377 u106 106),Z909,Z909⟩,⟨(R u65 Z1703 65),Z5864,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z7446 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4793 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5515,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1937,Z6835,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7659,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4903 u76 76),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1265 121),Z5650,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6937,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3359⟩,⟨⟨(R u7 Z719 7),Z5209,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5750,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2444 107),Z7169,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3641⟩⟩,⟨⟨⟨Z163,(R (R Z4473 u100 100) u106 106),Z163,Z163⟩,⟨(R u84 Z997 84),Z5413,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1757,Z6728,Z1757,Z1757⟩,⟨Z2827,Z7503,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4819 u48 48) u76 76) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z6858,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z7727,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z553,Z4964,Z553,Z553⟩,⟨Z1322,(R (R Z5669 u100 100) u106 106),Z1322,Z1322⟩,⟨(R u107 Z2233 107),Z6983,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3417⟩,⟨⟨Z761,(R (R (R Z5251 u48 48) u100 100) u112 112),Z761,Z761⟩,⟨Z1581,(R Z5780 u106 106),Z1581,Z1581⟩,⟨(R u121 Z2548 121),Z7227,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z782 u48 48),(R Z5257 u100 100),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1586,(R Z5785 u106 106),Z1586,Z1586⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7243,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4487 u48 48) u100 100) u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1004 84),Z5426,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1763 u106 106),Z6736,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2836,Z7518,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z361 71),(R Z4833 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R (R Z5567 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z6868,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z7740 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z564,Z4978,Z564,Z564⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5682 u100 100),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u107 Z2238 107),(R Z6995 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3927 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1606,Z5835,Z1606,Z1606⟩,⟨(R u116 Z2642 116),Z7300,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z287,(R (R Z4650 u48 48) u112 112),Z287,Z287⟩,⟨Z1030,(R Z5453 u100 100),Z1030,Z1030⟩,⟨Z1823,Z6771,Z1823,Z1823⟩,⟨Z2859,(R Z7578 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),(R Z4853 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R Z5594 u100 100),Z1197,Z1197⟩,⟨Z2031,Z6896,Z2031,Z2031⟩,⟨Z3231,(R Z7762 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z649,(R (R (R Z5014 u48 48) u106 106) u112 112),Z649,Z649⟩,⟨Z1388,(R Z5699 u100 100),Z1388,Z1388⟩,⟨Z2310,Z7060,Z2310,Z2310⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R (R Z5353 u100 100) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1663 1),(R (R Z5852 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2694 116),Z7407,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4748 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1067,Z5496,Z1067,Z1067⟩,⟨Z1909,Z6813,Z1909,Z1909⟩,⟨Z2888,Z7622,Z2888,Z2888⟩⟩,⟨⟨Z459,(R (R (R Z4885 u48 48) u76 76) u112 112),Z459,Z459⟩,⟨Z1224,Z5630,Z1224,Z1224⟩,⟨(R u57 Z2089 57),Z6920,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7799,Z3321,Z3321⟩⟩,⟨⟨Z689,Z5044,Z689,Z689⟩,⟨(R Z1443 u76 76),(R (R Z5725 u48 48) u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R u110 (R Z2396 u106 106) 110) u112 112),(R Z7128 u28 28),(R (R u110 (R Z2396 u106 106) 110) u112 112),(R (R u110 (R Z2396 u106 106) 110) u112 112)⟩,Z3548⟩⟩,⟨⟨⟨Z87,(R (R Z4344 u48 48) u112 112),Z87,Z87⟩,⟨(R Z938 u20 20),Z5391,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1720,Z5872,Z1720,Z1720⟩,⟨Z2757,Z7457,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z329 71),(R Z4799 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5524 u100 100),Z1114,Z1114⟩,⟨Z1954,(R Z6842 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2955 121),(R Z7690 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4940 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1276 121),(R Z5657 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2219 107),Z6950,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3378⟩,⟨⟨(R u71 Z733 71),(R Z5223 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1555,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1555,Z1555⟩,⟨(R u57 Z2512 57),Z7183,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3754,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z805 u76 76),(R (R (R Z5270 u48 48) u106 106) u112 112),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1591,(R (R Z5817 u48 48) u112 112),Z1591,Z1591⟩,⟨(R u116 Z2589 116),(R Z7249 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4508 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5436 u48 48) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1787 u43 43),Z6751,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2842,(R Z7526 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4839 u76 76) u100 100) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z5574,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),Z6884,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7744 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z618,Z4990,Z618,Z618⟩,⟨Z1359,(R Z5686 u100 100),Z1359,Z1359⟩,⟨Z2242,Z7001,Z2242,Z2242⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3988 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z5315 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5840 u48 48) u112 112),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2646 116),Z7320,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z293,(R (R Z4666 u48 48) u112 112),Z293,Z293⟩,⟨Z1044,Z5462,Z1044,Z1044⟩,⟨Z1831,Z6785,Z1831,Z1831⟩,⟨Z2864,(R Z7590 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4862 u76 76) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z5598 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2053,Z6901,Z2053,Z2053⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7770,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z653,(R Z5019 u106 106),Z653,Z653⟩,⟨Z1392,(R Z5703 u100 100),Z1392,Z1392⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7073,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4192,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R Z5360 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1689 65),Z5856,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7430,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4774 u76 76) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1074,Z5502,Z1074,Z1074⟩,⟨Z1921,(R Z6819 u28 28),Z1921,Z1921⟩,⟨(R u116 Z2910 116),Z7638,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z464,(R Z4889 u76 76),Z464,Z464⟩,⟨Z1228,(R (R Z5637 u48 48) u112 112),Z1228,Z1228⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6924,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3326,Z7833,Z3326,Z3326⟩⟩,⟨⟨(R Z699 u94 94),Z5054,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5734 u48 48) u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2425 u48 48),(R Z7132 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4396 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5395,Z943,Z943⟩,⟨Z1729,Z6716,Z1729,Z1729⟩,⟨(R (R Z2766 u118 118) u125 125),Z7475,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5528 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u110 Z1961 110),(R Z6847 u28 28),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2962 121),Z7697,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4949,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1282,(R Z5661 u100 100),Z1282,Z1282⟩,⟨(R u107 Z2223 107),Z6965,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3385⟩,⟨⟨(R u71 Z742 71),Z5239,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1563,(R (R (R Z5772 u48 48) u106 106) u112 112),Z1563,Z1563⟩,⟨(R u57 Z2525 57),Z7203,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z809 u76 76) u112 112),Z5290,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1597,(R (R Z5821 u48 48) u112 112),Z1597,Z1597⟩,⟨(R (R Z2611 u118 118) u122 122),Z7261,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5443 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1791 u43 43),Z6758,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2850,Z7535,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4844 u76 76) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),Z5584,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z6888,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7750 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z625,(R Z4996 u100 100),Z625,Z625⟩,⟨Z1370,(R (R (R Z5690 u48 48) u100 100) u112 112),Z1370,Z1370⟩,⟨Z2262,Z7021,Z2262,Z2262⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4012 u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R (R Z5320 u48 48) u112 112),Z859,Z859⟩,⟨Z1640,(R (R Z5844 u48 48) u112 112),Z1640,Z1640⟩,⟨Z2652,Z7337,Z2652,Z2652⟩⟩,⟨⟨Z297,(R Z4736 u76 76),Z297,Z297⟩,⟨Z1051,(R (R Z5481 u48 48) u112 112),Z1051,Z1051⟩,⟨Z1871,Z6794,Z1871,Z1871⟩,⟨Z2869,(R Z7594 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4866 u76 76) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),(R Z5614 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2072,Z6906,Z2072,Z2072⟩,⟨Z3257,Z7777,Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5031,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1424,(R Z5707 u100 100),Z1424,Z1424⟩,⟨(R u110 Z2330 110),Z7083,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),Z5371,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1698 65),Z5861,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7443,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4782 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R Z5509 u100 100),Z1079,Z1079⟩,⟨Z1925,(R Z6829 u28 28),Z1925,Z1925⟩,⟨(R (R Z2928 u118 118) u128 128),Z7652,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4898 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u57 Z1242 57),Z5645,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z6931,Z2145,Z2145⟩,Z3353⟩,⟨⟨(R u7 Z713 7),(R (R Z5201 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,Z5738,Z1487,Z1487⟩,⟨(R u107 Z2440 107),Z7141,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4467,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5400 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1735,(R Z6721 u28 28),Z1735,Z1735⟩,⟨(R Z2771 u125 125),(R Z7491 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4812 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5532 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1973 u118 118),Z6852,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3019 57),Z7719,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z548,Z4953,Z548,Z548⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5666 u100 100) u106 106),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2228 107),Z6977,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3412⟩,⟨⟨(R u71 Z749 71),(R Z5247 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1578,(R Z5777 u106 106),Z1578,Z1578⟩,⟨(R u121 Z2542 121),Z7216,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z5297 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1602,Z5825,Z1602,Z1602⟩,⟨Z2632,Z7295,Z2632,Z2632⟩⟩,⟨⟨Z269,(R (R Z4623 u48 48) u112 112),Z269,Z269⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5449 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1814 u100 100),Z6766,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2854,Z7567,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4848 u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5590 u100 100),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z6892,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3105 116),(R Z7755 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z635,(R Z5000 u100 100),Z635,Z635⟩,⟨Z1379,(R Z5695 u100 100),Z1379,Z1379⟩,⟨(R Z2268 u48 48),Z7049,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4030 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,Z5338,Z882,Z882⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5848 u48 48) u112 112),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2658,Z7352,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4744 u48 48) u76 76) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R (R Z5490 u48 48) u112 112),Z1058,Z1058⟩,⟨Z1895,Z6805,Z1895,Z1895⟩,⟨Z2875,Z7607,Z2875,Z2875⟩⟩,⟨⟨Z450,(R Z4879 u76 76),Z450,Z450⟩,⟨(R u84 Z1220 84),Z5626,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2080 u112 112),Z6912,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R Z3263 u125 125),Z7790,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z680,(R (R Z5036 u48 48) u112 112),Z680,Z680⟩,⟨(R u84 Z1431 84),(R Z5712 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2347 u125 125),Z7103,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4276 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,(R Z5379 u106 106),Z910,Z910⟩,⟨(R u65 Z1704 65),Z5866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7448 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4794 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5516,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6838,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z7663,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4925 u100 100),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u121 Z1268 121),Z5652,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6938,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3372⟩,⟨⟨(R u7 Z720 7),(R Z5210 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5752,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u107 Z2446 107),Z7174,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3642⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4475 u100 100) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),(R Z5419 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6730,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2828,Z7507,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z341 7),(R Z4820 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5548 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z6859,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R Z7733 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z555,Z4965,Z555,Z555⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5670 u100 100) u106 106),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u107 Z2234 107),Z6988,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3418⟩,⟨⟨Z770,(R Z5252 u100 100),Z770,Z770⟩,⟨Z1582,(R Z5781 u106 106),Z1582,Z1582⟩,⟨(R u121 Z2550 121),Z7232,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u48 48),(R Z5258 u106 106),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1588,(R Z5786 u106 106),Z1588,Z1588⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7244,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4488 u48 48) u100 100) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5429,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z6738 u28 28),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2837,(R Z7522 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z362 71),(R Z4836 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R (R Z5568 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z6870,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),(R Z7741 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z599,(R Z4979 u100 100),Z599,Z599⟩,⟨Z1341,(R Z5683 u100 100),Z1341,Z1341⟩,⟨(R u107 Z2239 107),(R Z6996 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3975 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z5308,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1614,Z5837,Z1614,Z1614⟩,⟨(R u116 Z2643 116),Z7308,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z289,(R (R Z4651 u48 48) u112 112),Z289,Z289⟩,⟨Z1032,(R Z5454 u106 106),Z1032,Z1032⟩,⟨Z1825,Z6773,Z1825,Z1825⟩,⟨Z2860,Z7583,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z418 65),(R Z4857 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,(R Z5595 u100 100),Z1202,Z1202⟩,⟨Z2042,Z6897,Z2042,Z2042⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7763 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z650,(R Z5015 u106 106),Z650,Z650⟩,⟨Z1389,(R Z5700 u100 100),Z1389,Z1389⟩,⟨Z2313,Z7061,Z2313,Z2313⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4095 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R Z5355 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1666 1),Z5853,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7413 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4749 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1070,Z5497,Z1070,Z1070⟩,⟨Z1914,Z6814,Z1914,Z1914⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7623,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z460,(R (R (R Z4886 u48 48) u76 76) u112 112),Z460,Z460⟩,⟨(R u84 Z1225 84),(R (R Z5632 u48 48) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2100 57),Z6921,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3322,Z7808,Z3322,Z3322⟩⟩,⟨⟨(R u110 Z691 110),Z5045,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1447,Z5726,Z1447,Z1447⟩,⟨Z2401,(R Z7129 u28 28),Z2401,Z2401⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z5392,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1723,Z6713,Z1723,Z1723⟩,⟨Z2758,Z7460,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z330 71),(R Z4800 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5525 u48 48) u100 100) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u110 Z1955 110),(R Z6843 u28 28),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2956 121),(R Z7692 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4944,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5658 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2220 107),Z6955,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3380⟩,⟨⟨(R u71 Z736 71),Z5233,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1557,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1557,Z1557⟩,⟨(R u57 Z2515 57),Z7187,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5275 u106 106),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1592,(R (R Z5818 u48 48) u112 112),Z1592,Z1592⟩,⟨(R u116 Z2590 116),(R Z7250 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4528 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5437,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1788,Z6752,Z1788,Z1788⟩,⟨Z2843,(R Z7527 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4841 u76 76) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z5575,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),Z6885,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),(R Z7745 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z620,(R (R Z4992 u100 100) u106 106),Z620,Z620⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R (R Z5687 u48 48) u100 100) u112 112),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2256,Z7004,Z2256,Z2256⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3992 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z5316,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5841 u48 48) u112 112),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2647 116),Z7321,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z294,(R (R Z4667 u48 48) u112 112),Z294,Z294⟩,⟨Z1046,(R (R (R Z5466 u48 48) u106 106) u112 112),Z1046,Z1046⟩,⟨Z1833,Z6787,Z1833,Z1833⟩,⟨Z2865,(R Z7591 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4863 u76 76) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5602,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2054 u48 48),Z6903,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3254,Z7771,Z3254,Z3254⟩⟩,⟨⟨Z654,(R Z5020 u106 106),Z654,Z654⟩,⟨Z1393,(R Z5704 u100 100),Z1393,Z1393⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7074,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z5361 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1692 65),Z5857,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2703 116),Z7435,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4776 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1075,Z5504,Z1075,Z1075⟩,⟨Z1922,Z6821,Z1922,Z1922⟩,⟨(R u116 Z2911 116),Z7639,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z472,(R Z4891 u76 76),Z472,Z472⟩,⟨Z1232,Z5641,Z1232,Z1232⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6925,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3328,Z7845,Z3328,Z3328⟩⟩,⟨⟨Z705,(R Z5196 u100 100),Z705,Z705⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5735 u48 48) u112 112),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2426 u43 43) u48 48),(R Z7133 u28 28),(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4416,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z944 84),Z5396,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1731,Z6717,Z1731,Z1731⟩,⟨(R (R Z2767 u118 118) u125 125),Z7479,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4807 u76 76),Z334,Z334⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5529 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1963,Z6848,Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z7701,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4950,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1288,(R Z5662 u100 100),Z1288,Z1288⟩,⟨(R u107 Z2224 107),Z6966,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3386⟩,⟨⟨(R u71 Z745 71),(R (R Z5240 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1566,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1566,Z1566⟩,⟨(R u121 Z2535 121),Z7204,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5292 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1598,(R (R Z5822 u48 48) u112 112),Z1598,Z1598⟩,⟨Z2613,Z7268,Z2613,Z2613⟩⟩,⟨⟨Z247,(R (R (R Z4563 u48 48) u106 106) u112 112),Z247,Z247⟩,⟨(R u84 Z1013 84),(R (R Z5444 u100 100) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u107 Z1802 107),Z6760,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2851,Z7542,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4845 u76 76) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5586,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),Z6889,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7751 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z628,(R Z4997 u100 100),Z628,Z628⟩,⟨Z1372,(R (R (R Z5691 u48 48) u100 100) u112 112),Z1372,Z1372⟩,⟨(R (R Z2264 u43 43) u48 48),Z7026,(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4020 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z5325,Z864,Z864⟩,⟨Z1649,(R (R Z5845 u48 48) u112 112),Z1649,Z1649⟩,⟨Z2655,Z7338,Z2655,Z2655⟩⟩,⟨⟨Z298,(R Z4737 u76 76),Z298,Z298⟩,⟨Z1053,Z5482,Z1053,Z1053⟩,⟨Z1879,Z6795,Z1879,Z1879⟩,⟨Z2872,(R Z7596 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z436,(R (R Z4867 u76 76) u106 106),Z436,Z436⟩,⟨(R u84 Z1215 84),(R Z5615 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z6907 u28 28),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7778,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5032,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1425 84),(R Z5709 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2332,Z7084,Z2332,Z2332⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4256,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1700 65),Z5862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7444 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4787 u76 76) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R Z5511 u106 106),Z1082,Z1082⟩,⟨Z1928,Z6831,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z7654,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4899 u76 76),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u57 Z1245 57),Z5646,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2151,Z6934,Z2151,Z2151⟩,Z3355⟩,⟨⟨(R u7 Z714 7),Z5206,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1490,Z5741,Z1490,Z1490⟩,⟨Z2441,Z7148,Z2441,Z2441⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z4468,Z141,Z141⟩,⟨(R u84 Z952 84),(R (R Z5401 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1737,Z6726,Z1737,Z1737⟩,⟨Z2825,Z7500,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R Z4813 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5536,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z6855,Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z7723,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z550,(R Z4954 u100 100),Z550,Z550⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5667 u100 100) u106 106),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2230 107),Z6978,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3413⟩,⟨⟨(R u71 Z751 71),(R (R Z5248 u100 100) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1579,(R Z5778 u106 106),Z1579,Z1579⟩,⟨(R u121 Z2544 121),(R Z7217 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),Z5300,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1603,Z5826,Z1603,Z1603⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7297 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z270,(R (R Z4624 u48 48) u112 112),Z270,Z270⟩,⟨(R u84 Z1017 84),(R Z5450 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1819,Z6767,Z1819,Z1819⟩,⟨Z2855,(R Z7568 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4849 u76 76) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,(R (R (R Z5591 u48 48) u100 100) u112 112),Z1184,Z1184⟩,⟨(R u71 Z2023 71),Z6893,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z3117 116),(R Z7758 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z644,(R Z5001 u100 100),Z644,Z644⟩,⟨Z1381,(R Z5696 u100 100),Z1381,Z1381⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z7056,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4044 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,(R Z5340 u100 100),Z884,Z884⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5849 u48 48) u112 112),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2659,(R Z7353 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z305 7),(R Z4745 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R (R Z5492 u48 48) u112 112),Z1060,Z1060⟩,⟨Z1897,Z6807,Z1897,Z1897⟩,⟨Z2876,Z7608,Z2876,Z2876⟩⟩,⟨⟨Z452,(R Z4882 u76 76),Z452,Z452⟩,⟨(R u84 Z1221 84),Z5627,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6913,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3317,Z7791,Z3317,Z3317⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z5037 u48 48) u112 112),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1433,(R Z5713 u106 106),Z1433,Z1433⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7107,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4300,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,(R Z5380 u106 106),Z915,Z915⟩,⟨Z1706,Z5868,Z1706,Z1706⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7449 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4796 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,Z5519,Z1103,Z1103⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6839 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z7674,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z496,Z4929,Z496,Z496⟩,⟨(R u121 Z1270 121),(R (R Z5653 u100 100) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6939,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3373⟩,⟨⟨(R u7 Z722 7),Z5220,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5761 u48 48) u106 106) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2451 u112 112),Z7176,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3644⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4476 u100 100) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5421 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6731,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2830,Z7508,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z342 7),(R Z4824 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5549 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),Z6862,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R Z7734 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,Z4966,Z557,Z557⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5671 u100 100) u106 106),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u107 Z2235 107),(R Z6992 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3420⟩,⟨⟨Z772,(R Z5253 u100 100),Z772,Z772⟩,⟨Z1583,(R Z5782 u106 106),Z1583,Z1583⟩,⟨(R u121 Z2551 121),Z7233,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37021 ok37021)
