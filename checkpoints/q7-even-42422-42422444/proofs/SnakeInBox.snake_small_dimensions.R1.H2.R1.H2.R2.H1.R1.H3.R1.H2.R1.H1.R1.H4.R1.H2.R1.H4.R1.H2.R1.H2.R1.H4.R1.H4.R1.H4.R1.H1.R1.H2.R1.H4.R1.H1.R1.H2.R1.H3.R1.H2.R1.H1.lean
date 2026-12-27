import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36953 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211543) (lf 8781650092559614853200) (lf 90117)) (node (lf 85837127663781805736280076) (lf 6346382606463792283672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512599404548) (lf 123158993387596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9445746397716005191888) (lf 6272640657369000624136) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 352267) (lf 3178833) (lf 352267) (lf 352267)) (node (lf 6778298403) (lf 1035951069798907928) (lf 6778298403) (lf 6778298403)) (node (lf 58829979607107) (lf 131956428636266) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642343) (lf 8781587004781436207116) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 3441021) (lf 11879587985) (lf 11879587985)) (node (lf 33538124898341) (lf 9150611967044938924060) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448525) (lf 1130488178931875862) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913457) (lf 8781442895090918227990) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 1116991672963498036) (lf 1253401) (lf 1253401)) (node (lf 134152566751380) (lf 9150503893848021368884) (lf 134152566751380) (lf 134152566751380)) (node (lf 136903762043093) (lf 1130517867088445482) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121032793) (lf 8781415882289246978086) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (node (lf 2214846487) (lf 7895981166252251250712) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 1117009263874228308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 8781650052977196253192) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479093893) (lf 3490139) (lf 112710479093893) (lf 112710479093893)) (node (lf 1026919682631049348) (lf 7822194192156302082076) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921869) (lf 138001997799494) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016101) (lf 7674539170375017906196) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161207443) (lf 83572212580376) (lf 14161207443) (lf 14161207443)) (node (lf 1062944631225090188) (lf 7527109346167288709164) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1130494776270176282) (lf 6107603027) (lf 6107603027)) (node (lf 8892402629997261095088) (lf 8191327228716233981974) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893717) (lf 1026932874555457612) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 1116991671688183860) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 138002668585022) (lf 16711884953) (lf 16711884953)) (node (lf 2105589) (lf 8560262121186212380714) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 9150395792063801491480) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1080981565830021206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616135) (lf 8559955859918876213260) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187979) (lf 3457383) (lf 1187979) (lf 1187979)) (node (lf 7046750217) (lf 8855247889082935050268) (lf 7046750217) (lf 7046750217)) (node (lf 8707854109071898132620) (lf 1130525561388253192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 8781397857995132813332) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136283283) (lf 85771235835932) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 954857686116761644) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 1130512368859136032) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 7969885237237047148570) (lf 2023651) (lf 2023651))) (node (node (lf 972865490711134356) (lf 1026938372113596502) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094074925) (lf 918836585679126586) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 1130525565817438282) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 936857579513495614) (lf 2105585) (lf 2105585)))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 1008922874964770840) (lf 1335331) (lf 1335331)) (node (lf 15637979273) (lf 136354475212890) (lf 15637979273) (lf 15637979273)) (node (lf 131407143526567) (lf 6272613637970259607564) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 3359091) (lf 1140957193) (lf 1140957193)) (node (lf 90068884478223274941366282) (lf 1008922875233206300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1103500665357533196) (lf 14966989007) (lf 14966989007)) (node (lf 7449960551) (lf 8781650059574266019860) (lf 7449960551) (lf 7449960551))) (node (node (lf 7822230220957885309060) (lf 1035922481624170540) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 9150620983040286703660) (lf 1482931) (lf 1482931)) (node (lf 122609976631495) (lf 1130496976098770982) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007253) (lf 8560262115688654241824) (lf 2007253) (lf 2007253))) (node (node (lf 102814874558611) (lf 131956428857456) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 1035930175990972474) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 5682227753418909384712) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260681) (lf 7969930297422576746566) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 8781695136252470034526) (lf 155659)) (node (lf 121506840682651) (lf 7822122132363240767512) (lf 121506840682651) (lf 121506840682651)) (node (lf 15369543875) (lf 8855464088253328293964) (lf 15369543875) (lf 15369543875)) (node (lf 9445746397715736690848) (lf 8560036922513145774088) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1400971) (lf 3293521) (lf 1400971) (lf 1400971)) (node (lf 55528894341157) (lf 1026904285038542872) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 9150621013826612281444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161893) (lf 8781650055176219508748) (lf 7584161893) (lf 7584161893))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 90673421238059478307651620) (lf 9150666010240467468316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206733) (lf 1130496975025029142) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992464) (lf 7453367393773962166294) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 48929945346069) (lf 123157785698362) (lf 48929945346069) (lf 48929945346069)) (node (lf 16577257623) (lf 8486457135990288580660) (lf 16577257623) (lf 16577257623)) (node (lf 123709622509721) (lf 1130534359763107882) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153058410315284712) (lf 8191327237512327004198) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1335435) (lf 3260711) (lf 1335435) (lf 1335435)) (node (lf 4228112411) (lf 8855211858086892765208) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 1080987070099226708) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076771388835266596) (lf 5903624713299868942348) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7526974222789667537028) (lf 3318163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745419427) (lf 8486276978811053899804) (lf 11745419427) (lf 11745419427)) (node (lf 59928820162629) (lf 1130485978969063432) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076604459) (lf 6125039689778361270292) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 1026904287253135384) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 8486340038001930223660) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1130511268944838682) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 8781695096670051434518) (lf 958563) (lf 958563))) (node (node (lf 5972893705) (lf 1117004867103031372) (lf 5972893705) (lf 5972893705)) (node (lf 34638576115755) (lf 1080987067951743028) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398212635) (lf 138004682096702) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058959936815324) (lf 1071953475719905328) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 10805829789) (lf 837753099614896152) (lf 10805829789) (lf 10805829789)) (node (lf 13356277897) (lf 1080987070233444438) (lf 13356277897) (lf 13356277897)) (node (lf 65428391780423) (lf 7674521151578461880332) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695889) (lf 3391851) (lf 1695889) (lf 1695889)) (node (lf 303113) (lf 1008908581581832220) (lf 303113) (lf 303113)) (node (lf 5436465227) (lf 1130484879725854732) (lf 5436465227) (lf 5436465227)) (node (lf 7315497005) (lf 936830091722735636) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190661) (lf 85771235967004) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703087) (lf 9150548925446248644652) (lf 7583703087) (lf 7583703087)) (node (lf 9003002017000365523092) (lf 1130525562998865952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056403) (lf 8191327230915257237530) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 15033491546) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 8855392020763685584954) (lf 4228341807) (lf 4228341807)) (node (lf 15101305045) (lf 1130525566220091472) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 999913472794427454) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3293509) (lf 1237127) (lf 1237127)) (node (lf 6644129827) (lf 8855392002071987912728) (lf 6644129827) (lf 6644129827)) (node (lf 15638143113) (lf 1117018059967332442) (lf 15638143113) (lf 15638143113)) (node (lf 131407143297191) (lf 8560009903114404757516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 3252619) (lf 3288473609) (lf 3288473609)) (node (lf 102815948431523) (lf 9150539909450900865052) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 1130488178797658132) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 8781343815899115896854) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517438318590189256710) (lf 837768496066019380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532083) (lf 7822257255745224917044) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571270) (lf 1130512369261789222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 7969741127546529169444) (lf 8121147495) (lf 8121147495))) (node (node (lf 837755303000948874) (lf 125353654567012) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13624713411) (lf 1008922878454431820) (lf 13624713411) (lf 13624713411)) (node (lf 123160269275294) (lf 5903624711100845686792) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244301) (lf 8560262136579375169606) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 121506840682645) (lf 8486204919017992585240) (lf 121506840682645) (lf 121506840682645)) (node (lf 14295867589) (lf 1080976068272013388) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 7453250292487068925960) (lf 7181475939) (lf 7181475939))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517413499013) (lf 8855473066865280729112) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 1080990361923174502) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132506789404901) (lf 7969669061156398088212) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3422773267) (lf 3506559) (lf 3422773267) (lf 3422773267)) (node (lf 97318390292645) (lf 7896017206044386557996) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 1130514567211335702) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 8560181045397803286550) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910025) (lf 102263641948218) (lf 1677910025) (lf 1677910025)) (node (lf 135251876954262) (lf 1008923976355463220) (lf 135251876954262) (lf 135251876954262)) (node (lf 15101272277) (lf 1130517867491098672) (lf 15101272277) (lf 15101272277)) (node (lf 2056379) (lf 8781695105466144456742) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 6375858207) (lf 7822230218754297856024) (lf 6375858207) (lf 6375858207)) (node (lf 13893165251) (lf 8855473099850629562452) (lf 13893165251) (lf 13893165251)) (node (lf 128108474179749) (lf 6493920523659648335884) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 253969) (lf 3391845) (lf 253969) (lf 253969)) (node (lf 3288653861) (lf 6862999529118679597084) (lf 3288653861) (lf 3288653861)) (node (lf 114912724082885) (lf 1130496974085505032) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164705535279146) (lf 7674566191972782178324) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 46732801187861) (lf 83572212711448) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 1008918478260371500) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1130522264061280282) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 7305631313796454940698) (lf 679987) (lf 679987))) (node (node (lf 88520954929289) (lf 1026937272601968724) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584825526706189451290) (lf 9150611980239078457396) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287955625001034) (lf 1130514570432561222) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 7449862207) (lf 8781541988576371720240) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 123705863938201) (lf 1008918476918194200) (lf 123705863938201) (lf 123705863938201)) (node (lf 15638143175) (lf 1035945569153761366) (lf 15638143175) (lf 15638143175)) (node (lf 131407277777123) (lf 6125012663782550487052) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1302663) (lf 3539307) (lf 1302663) (lf 1302663)) (node (lf 860209) (lf 8855274910680699322396) (lf 860209) (lf 860209)) (node (lf 5302214727) (lf 1130493675819008012) (lf 5302214727) (lf 5302214727)) (node (lf 15906676941) (lf 7674755343157132083220) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 837764098019508268) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174686383) (lf 1026943871886327852) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 1130496975964553252) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 8781650062872800903194) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 126450683035659) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441952) (lf 123157785296954) (lf 1441952) (lf 1441952)) (node (lf 14832803997) (lf 1130531064315183192) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 1071978764487606334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 3260743) (lf 1677860873) (lf 1677860873)) (node (lf 15235063971) (lf 8412679151501408124952) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874094915720) (lf 1117024657037197402) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8781695141208057757862) (lf 7453250294686092181516) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (node (lf 837765199746654346) (lf 85769021243420) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8781650092566125297862) (lf 1130500273425743892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317645164718) (lf 8560054944608236683286) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10268893331) (lf 98965375369268) (lf 10268893331) (lf 10268893331)) (node (lf 12550824083) (lf 837768493851426868) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1130525563401519142) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8560081973902582349860) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 126453166194790) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 9150539935839179931724) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 8559964864919107715080) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211535) (lf 8781695123058330501190) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 990878240020267148) (lf 6641602569237720039448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543813) (lf 8486466160781729382484) (lf 15369543813) (lf 15369543813)) (node (lf 15369789603) (lf 8560199052099731406856) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (node (lf 810742502000967812) (lf 9150666008041444212760) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 137998105485324) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 6125012668180596998164) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013707411) (lf 837753102903230488) (lf 12013707411) (lf 12013707411)) (node (lf 130304007577765) (lf 8486313016404165951532) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948497) (lf 1130531059885998102) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314353) (lf 7969930271034297679894) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214797333) (lf 954875280517398604) (lf 2214797333) (lf 2214797333)) (node (lf 991285) (lf 9150548929844295155764) (lf 991285) (lf 991285)) (node (lf 14564368537) (lf 1130534360165761072) (lf 14564368537) (lf 14564368537)) (node (lf 1711431637323710524) (lf 8781541985277836836906) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (node (lf 10671579287) (lf 8412526029114077249560) (lf 10671579287) (lf 10671579287)) (node (lf 15503843527) (lf 9150666041026793046100) (lf 15503843527) (lf 15503843527)) (node (lf 9003056068993060733092) (lf 7453151215494289850380) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 385035) (lf 3539301) (lf 385035) (lf 385035)) (node (lf 3288653833) (lf 810733700873879580) (lf 3288653833) (lf 3288653833)) (node (lf 114912724033677) (lf 1130514566271811592) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742821) (lf 6125057704176870785044) (lf 7315742821) (lf 7315742821))) (node (node (lf 99516071190675) (lf 810733704162213916) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 8855355984270085161004) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 1130494776672829472) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007267) (lf 6272631660065350516762) (lf 2007267) (lf 2007267))) (node (node (lf 119307817394325) (lf 1117009265149542484) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126002723126591642) (lf 1116991671688314932) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765570287405265141786) (lf 1130531063107223622) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018097) (lf 8560262124484747264048) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3244351) (lf 13221666949) (lf 13221666949)) (node (lf 123705863905425) (lf 8855355973274968883224) (lf 123705863905425) (lf 123705863905425)) (node (lf 15638077637) (lf 125359358771290) (lf 15638077637) (lf 15638077637)) (node (lf 131407277777063) (lf 7453178237092054122508) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 3408241) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 8486421093999130017820) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 137998105034764) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 8781587009179482718228) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822122132367603810436) (lf 94567328858156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686353) (lf 1117015864433901612) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 1130517866685792292) (lf 119311441748119) (lf 119311441748119)) (node (lf 958549) (lf 8560181050895361425440) (lf 958549) (lf 958549))) (node (node (lf 85232590831888008332066826) (lf 126458870685798) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17181311136) (lf 1116994970223067194) (lf 17181311136) (lf 17181311136)) (node (lf 6376087639) (lf 1071978764957499486) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 8781650085962545086532) (lf 3383707) (lf 3383707)))) (node (node (node (lf 684626317392527492) (lf 3195211) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013887651) (lf 123155503595544) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 1117018066946818148) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 8781532961585907662860) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3219847) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131685) (lf 1080987066341130268) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220432) (lf 1130517865612050452) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1974385) (lf 7305703369191469744150) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 1035926877187244043) (lf 10671546515) (lf 10671546515)) (node (lf 3557072917) (lf 1008918478797242420) (lf 3557072917) (lf 3557072917)) (node (lf 66526426865689) (lf 138000118300714) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023655) (lf 8781623046772594769956) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 1117019160754192486) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 123158993256524) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 6272631650169745866760) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326223) (lf 8781650089261079969866) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3227927) (lf 8560289168072744091736) (lf 155653)) (node (lf 85837127663780156267462668) (lf 6641530511643681980440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 1080987069562355788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8302034753247350751392) (lf 6494001586253917896712) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 614411) (lf 3211601) (lf 614411) (lf 614411)) (node (lf 3557138469) (lf 123155503726616) (lf 3557138469) (lf 3557138469)) (node (lf 99739700883462732043010058) (lf 136354475212906) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161895) (lf 8191327223218675843084) (lf 7584161895) (lf 7584161895))) (node (node (lf 14027071633) (lf 3473789) (lf 14027071633) (lf 14027071633)) (node (lf 24741897609229) (lf 1035913683316555804) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 1130491477466808342) (lf 15101206735) (lf 15101206735)) (node (lf 62129856716849) (lf 936831191234363414) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768341) (lf 918836587893719098) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098977826827436180) (lf 7896161325630509187124) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441764505) (lf 1130522265135022122) (lf 119311441764505) (lf 119311441764505)) (node (lf 13872496543863466164312) (lf 7969786164642314584102) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 4228128799) (lf 1008900884731887640) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 1026943874570682452) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 8781695088973470040072) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 112711552835717) (lf 3211615) (lf 112711552835717) (lf 112711552835717)) (node (lf 1368103) (lf 774704903854850076) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 138002668888144) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712081641) (lf 7969687075554907602964) (lf 16712081641) (lf 16712081641))) (node (node (lf 12013756563) (lf 123155503054855) (lf 12013756563) (lf 12013756563)) (node (lf 1062946280693858444) (lf 7822257251347178405932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 1130496975293464602) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107209818288) (lf 8560262110191096102934) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214797321) (lf 1035940071326973963) (lf 2214797321) (lf 2214797321)) (node (lf 34638710399019) (lf 1026943872423198772) (lf 34638710399019) (lf 34638710399019)) (node (lf 9150593986187843240088) (lf 138003205521470) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2105581) (lf 8781623050071129653290) (lf 2105581) (lf 2105581)))) (node (node (node (lf 4630618117) (lf 3522861) (lf 4630618117) (lf 4630618117)) (node (lf 10625473221738958618640) (lf 7527109335172172431384) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027382981) (lf 1117010363385856086) (lf 14027382981) (lf 14027382981)) (node (lf 61029942616103) (lf 8781316788803793485836) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 3260777) (lf 1187975) (lf 1187975)) (node (lf 401445) (lf 9150395794262824747036) (lf 401445) (lf 401445)) (node (lf 8707854107422429315212) (lf 1130531058946473992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 7453250299084138692628) (lf 7584194605) (lf 7584194605))) (node (node (lf 86321931657349) (lf 123155772432412) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040452267) (lf 8855392013067104190508) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 1130514567882424352) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023635) (lf 8560181047596826542106) (lf 2023635) (lf 2023635))) (node (node (lf 972861642219094152) (lf 1035945568885194763) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 7896161328929044070458) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 1130531063375659082) (lf 6241820749) (lf 6241820749)) (node (lf 2105569) (lf 1044943972181000254) (lf 2105569) (lf 2105569)))) (node (node (node (lf 319495) (lf 3178821) (lf 319495) (lf 319495)) (node (lf 2885984291) (lf 8412670144302153367576) (lf 2885984291) (lf 2885984291)) (node (lf 15638143185) (lf 1035953265466703962) (lf 15638143185) (lf 15638143185)) (node (lf 127008828350631) (lf 7305631306099873546252) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 3391859) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267570048622602) (lf 8486457122796149047324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 1130525561656688652) (lf 16040730831) (lf 16040730831)) (node (lf 7449960527) (lf 6493947550754970746902) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 94567328989228) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 1080958476085968940) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 1130500274633703462) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007221) (lf 8560289137286418513952) (lf 2007221) (lf 2007221))) (node (node (lf 6862900449933387776138) (lf 136354475335800) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5570650179) (lf 8855473085556978401338) (lf 5570650179) (lf 5570650179)) (node (lf 123160269340878) (lf 5903588682303826657288) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326217) (lf 8191291226307494019142) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286731) (lf 3162395) (lf 286731) (lf 286731)) (node (lf 86322065875085) (lf 7895909108658213191704) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 1035940071595622476) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746396616225063072) (lf 8781397851398063046664) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1663115) (lf 3342673) (lf 1663115) (lf 1663115)) (node (lf 99517413499043) (lf 8855464059666025971736) (lf 99517413499043) (lf 99517413499043)) (node (lf 113813212455107) (lf 1080989262411546724) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121032805) (lf 8781695091172493295628) (lf 8121032805) (lf 8121032805))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 90673421238059478307651596) (lf 6862999537914772619308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16174948557) (lf 1130500273559961622) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992432) (lf 7674728322658879438870) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 18143619768329) (lf 1026922978950807610) (lf 18143619768329) (lf 18143619768329)) (node (lf 11946737814) (lf 954862084163272756) (lf 11946737814) (lf 11946737814)) (node (lf 16711885015) (lf 138000520953904) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315284696) (lf 8560262118987189125158) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1597579) (lf 3309863) (lf 1597579) (lf 1597579)) (node (lf 6375596059) (lf 9150359763266782461976) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504384708614) (lf 1117015867118256212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 107598678076773038304034852) (lf 6051198665889813790732) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7527046280383705464964) (lf 3342687) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15503515811) (lf 774704904928591900) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 1130488177992351752) (lf 44535388872717) (lf 44535388872717)) (node (lf 58830516477995) (lf 6272613642368306118676) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 29139004497941) (lf 1035911484024225803) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 837764095804915756) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1130512368456482842) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 6051252716781923729434) (lf 974947) (lf 974947))) (node (node (lf 88520954929301) (lf 116557561413716) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576050203) (lf 1117015864970772532) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 1130514570298343492) (lf 52232909905995) (lf 52232909905995)) (node (lf 7986864223) (lf 7969885249331675054128) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 10000343173) (lf 10000343173)) (node (lf 10805829785) (lf 1008908581313396760) (lf 10805829785) (lf 10805829785)) (node (lf 14564335815) (lf 1117015867252473942) (lf 14564335815) (lf 14564335815)) (node (lf 61029808136231) (lf 8559964867118130970636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 3441003) (lf 1302667) (lf 1302667)) (node (lf 860197) (lf 8412553052910864777244) (lf 860197) (lf 860197)) (node (lf 5436465223) (lf 1130485979237498892) (lf 5436465223) (lf 5436465223)) (node (lf 16175177957) (lf 7453367392674450538516) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108257235077) (lf 1080949681804935196) (lf 117108257235077) (lf 117108257235077)) (node (lf 7583703085) (lf 123156845772844) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834291348) (lf 1130531060557086752) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056371) (lf 8560262112390119358490) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 15033524314) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 9150539925943575281722) (lf 4228341791) (lf 4228341791)) (node (lf 15101305037) (lf 1130531063778312272) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 1044949469739221054) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (node (lf 11208532131) (lf 9150539907251877609496) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766020804) (lf 126450951569498) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 135805189808295) (lf 6272631652368769122316) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957257) (lf 3375481) (lf 5435957257) (lf 5435957257)) (node (lf 102816082649251) (lf 1008923974744850460) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 1130491477332590612) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 8560009908611962896406) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777027746147745798) (lf 918833289358835764) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466531) (lf 837768492777685044) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571222) (lf 1130514568285077542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 8560036937906308562980) (lf 8121147479) (lf 8121147479))) (node (node (lf 837756402512576650) (lf 1080989264223535204) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161584323) (lf 8486457149184428113996) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 7969660047360073564168) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260685) (lf 8781623065464292442182) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548899) (lf 3375389) (lf 548899) (lf 548899)) (node (lf 720662262378037388) (lf 702645111867277336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369609413) (lf 1117004865827848268) (lf 15369609413) (lf 15369609413)) (node (lf 7181492323) (lf 8560054936911655288840) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229502117) (lf 9150620972045170425880) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263389532298) (lf 1117019159479009382) (lf 113263389532298) (lf 113263389532298)) (node (lf 136904835916005) (lf 8559964871516177481748) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5570256915) (lf 702645114081869848) (lf 5570256915) (lf 5570256915)) (node (lf 97318390292621) (lf 810742496966901804) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579089) (lf 1130517865746268182) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363505) (lf 8781541974282720559126) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 48929945346057) (lf 102263910383674) (lf 48929945346057) (lf 48929945346057)) (node (lf 16510140566) (lf 8486466143189543338036) (lf 16510140566) (lf 16510140566)) (node (lf 136904298930389) (lf 1130522265537675312) (lf 136904298930389) (lf 136904298930389)) (node (lf 893021) (lf 7969786166841337839658) (lf 893021) (lf 893021)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805829787) (lf 7896017195049270280216) (lf 10805829787) (lf 10805829787)) (node (lf 14430036163) (lf 9150621005030519259220) (lf 14430036163) (lf 14430036163)) (node (lf 130307497435301) (lf 666609714825691148) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385041) (lf 3424613) (lf 385041) (lf 385041)) (node (lf 319525) (lf 7527082315773431414812) (lf 319525) (lf 319525)) (node (lf 121510062301387) (lf 1130500272620437512) (lf 121510062301387) (lf 121510062301387)) (node (lf 13355929156955920744490) (lf 7969714097152671875092) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 83417800140907063963435012) (lf 1080947482781679640) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 8412634126500250615852) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1130525562596212762) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103079349665842) (lf 7453205266386399789082) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 119307817394327) (lf 1035944469373550603) (lf 119307817394327) (lf 119307817394327)) (node (lf 137451504287914) (lf 8855473082258443518004) (lf 137451504287914) (lf 137451504287914)) (node (lf 12765570287955625000986) (lf 1130517868967493702) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652382) (lf 8560199074089963962416) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 11074117765) (lf 3309885) (lf 11074117765) (lf 11074117765)) (node (lf 10805813393) (lf 8412634115505134338072) (lf 10805813393) (lf 10805813393)) (node (lf 14564253833) (lf 8855473100950141190230) (lf 14564253833) (lf 14564253833)) (node (lf 128108608643239) (lf 6272586616372495335436) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (node (lf 7046832137) (lf 9150422815860589019164) (lf 7046832137) (lf 7046832137)) (node (lf 6375989323) (lf 1130494775330652172) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 8560199058696801173524) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 918828891043889196) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686289) (lf 1035951071141085228) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 137999715647524) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 8191093047033168429088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738740763) (lf 9329000538) (lf 50031738740763) (lf 50031738740763)) (node (lf 2097328) (lf 1035930175722438714) (lf 2097328) (lf 2097328)) (node (lf 14832738461) (lf 1071975466422616152) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 8191291225207982391364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11476983971) (lf 8486466127796380549144) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766020744) (lf 1035953273654001764) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9076843046387410583718) (lf 7969759128750899150860) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731940489) (lf 3473785) (lf 9731940489) (lf 9731940489)) (node (lf 837764100167843978) (lf 1026943870812586012) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1712209) (lf 137998641905684) (lf 1712209) (lf 1712209)) (node (lf 131957436039342) (lf 8781415873493153955862) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 118207768879251) (lf 123157383012404) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 8855274923874838855732) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 1130531060959739942) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 999889283538468900) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477275) (lf 1080990361923141643) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161633475) (lf 1008923977966075980) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 5903651732698609958920) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244303) (lf 8560226109981379395658) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 990879889489035404) (lf 6862963498122637312024) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377247941) (lf 8855401042256591503444) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 8191327221019652587528) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 3391835) (lf 112710479126669) (lf 112710479126669)) (node (lf 1026919682631049378) (lf 6641602571436743295004) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388921925) (lf 137999716098084) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712016103) (lf 6272586620770541846548) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161191059) (lf 918817896196046872) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 810742498040643628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8855446076609906966672) (lf 1130534358420930582) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132506789224625) (lf 8191291199919214952470) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 48930482233365) (lf 112159514902604) (lf 48930482233365) (lf 48930482233365)) (node (lf 8120606745) (lf 123157382643764) (lf 8120606745) (lf 8120606745)) (node (lf 16711950553) (lf 138001863180350) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 7969903260431649685546) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 2483101701) (lf 2483101701)) (node (lf 14966579355) (lf 8486313005409049673752) (lf 14966579355) (lf 14966579355)) (node (lf 15503909063) (lf 1026938369496268886) (lf 15503909063) (lf 15503909063)) (node (lf 9003074083391570215076) (lf 7674512144379207122956) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647199) (lf 3359079) (lf 647199) (lf 647199)) (node (lf 7046832167) (lf 1008905283046899740) (lf 7046832167) (lf 7046832167)) (node (lf 8707854109071898132676) (lf 1130517864806744072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 6272631656766815633428) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108257235091) (lf 837755301926486044) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400518164) (lf 1130496975696117792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007251) (lf 6493992588950267789338) (lf 2007251) (lf 2007251))) (node (node (lf 119307817394313) (lf 123159664713814) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094124085) (lf 9150666023434607001652) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 1130534361642156102) (lf 1810525) (lf 1810525)) (node (lf 17249018081) (lf 8781623053369664536624) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221798021) (lf 3277119) (lf 13221798021) (lf 13221798021)) (node (lf 15100813465) (lf 9150503878454858579992) (lf 15100813465) (lf 15100813465)) (node (lf 14027366537) (lf 126458870415450) (lf 14027366537) (lf 14027366537)) (node (lf 135805324288167) (lf 7969687071156861091852) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695919) (lf 3441009) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 918820093004709916) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1130512367516958732) (lf 7449862223) (lf 7449862223)) (node (lf 7584211051) (lf 8191327227616722354196) (lf 7584211051) (lf 7584211051))) (node (node (lf 7822230220957885309074) (lf 123156846174252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1080961229026328720) (lf 1026915280154820652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881991) (lf 1130525563267301412) (lf 122610110881991) (lf 122610110881991)) (node (lf 958517) (lf 8560199065293870940192) (lf 958517) (lf 958517))) (node (node (lf 85232590957989897477251082) (lf 126458870415371) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 1117015865373425722) (lf 1597507) (lf 1597507)) (node (lf 6376087631) (lf 1130534363252768862) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 8781695121958818873412) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138699) (lf 3244363) (lf 1138699) (lf 1138699)) (node (lf 15235113123) (lf 83569997987864) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 126458870448230) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454243941) (lf 8560181039900245147660) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715081) (lf 3375485) (lf 10805715081) (lf 10805715081)) (node (lf 33538393350187) (lf 1117015863360159772) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716465226540220432) (lf 1130525562193559572) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856946257) (lf 7674638250666331865110) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429642899) (lf 1035926879670681652) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025196665124454420) (lf 8412634130898297126964) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1549304248486510616) (lf 1130511270018580522) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2023639) (lf 8560289139485441769508) (lf 2023639) (lf 2023639))) (node (node (lf 18143888187405) (lf 131950724382826) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 1117004865827717196) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 738665109840494600) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178773) (lf 8191327260602071187536) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 8781650096957661364312) (lf 548869)) (node (lf 88521223397525) (lf 6862891440528599253016) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758931139) (lf 1117015866581385292) (lf 13758931139) (lf 13758931139)) (node (lf 9445746397716005191840) (lf 7453232278088559411208) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1155211) (lf 3244369) (lf 1155211) (lf 1155211)) (node (lf 6778363941) (lf 1080987066072694808) (lf 6778363941) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 1117024664016584816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032807) (lf 8560262104693537964044) (lf 8121032807) (lf 8121032807))) (node (node (lf 14027202705) (lf 3506557) (lf 14027202705) (lf 14027202705)) (node (lf 33538393350181) (lf 8855473069064303984668) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174948559) (lf 1130493676490096662) (lf 16174948559) (lf 16174948559)) (node (lf 62129722499121) (lf 1044917583901868054) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13745439023113) (lf 102263641817146) (lf 13745439023113) (lf 13745439023113)) (node (lf 134152566636692) (lf 954862083089530932) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101272279) (lf 1130525563669954602) (lf 15101272279) (lf 15101272279)) (node (lf 141303956185305) (lf 8560081975002093977638) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 6375612447) (lf 8412490000317058220056) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 1035951073825439828) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076773038304280644) (lf 5534689831825006821388) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112711552966797) (lf 3244383) (lf 112711552966797) (lf 112711552966797)) (node (lf 6912598055) (lf 1008900885000323100) (lf 6912598055) (lf 6912598055)) (node (lf 42336231399437) (lf 138003608412254) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 8559982885914686996500) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161240211) (lf 123155503054859) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 1008908582655574060) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1130500273828397082) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464106941382832) (lf 8781623039076013375510) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 48930482233353) (lf 112159515033676) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638710399003) (lf 1035951071677956148) (lf 34638710399003) (lf 34638710399003)) (node (lf 52233044189259) (lf 138003608223806) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105565) (lf 8781650071668893925418) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 4630683653) (lf 4630683653)) (node (lf 10625473221738958618640) (lf 7822257240352062128152) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564253893) (lf 1026943874704900182) (lf 14564253893) (lf 14564253893)) (node (lf 57731273252903) (lf 7231799293808627335180) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302673) (lf 3309929) (lf 1302673) (lf 1302673)) (node (lf 3288637449) (lf 7527109337371195686940) (lf 3288637449) (lf 3288637449)) (node (lf 8707854109071898083468) (lf 1130534357481406472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 7674638249566820237332) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516339658901) (lf 1026906486276390940) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1130517866417356832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023603) (lf 8781559990880253329434) (lf 2023603) (lf 2023603))) (node (node (lf 972865490711134344) (lf 1035945571368353878) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094009373) (lf 1008922877246472250) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1130534361910591562) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 1044946171204288574) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3195205) (lf 581639) (lf 581639)) (node (lf 2886000675) (lf 8486457120597125791768) (lf 2886000675) (lf 2886000675)) (node (lf 14564335753) (lf 125351439925338) (lf 14564335753) (lf 14564335753)) (node (lf 135805726941383) (lf 7453205258689818394636) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957261) (lf 3424627) (lf 5435957261) (lf 5435957261)) (node (lf 90068884532267569981440010) (lf 954848890023739420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1130534357749841932) (lf 13893198023) (lf 13893198023)) (node (lf 7449927759) (lf 7674539171474529533974) (lf 7449927759) (lf 7449927759))) (node (node (lf 47830836387863) (lf 1080958477897957420) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 1116987273641803820) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068487) (lf 137999849865254) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 8781695102167609573408) (lf 2023543) (lf 2023543))) (node (node (lf 711654513434574986) (lf 136354475368568) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6644392003) (lf 1080966172667363386) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926440472734) (lf 5534689829625983565832) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178765) (lf 8560226107782356140102) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3195163) (lf 548875) (lf 548875)) (node (lf 121506572230805) (lf 702645110793535512) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840311491) (lf 8855473095452583051340) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 6494019600652427411464) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 125905692565667) (lf 9150611964845915668504) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263389532354) (lf 1117018059967381604) (lf 113263389532354) (lf 113263389532354)) (node (lf 8121098345) (lf 6493929535256949604372) (lf 8121098345) (lf 8121098345))) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238057828838834188) (lf 7527082324569524437036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432081) (lf 137998776123414) (lf 14027432081) (lf 14027432081)) (node (lf 13577312604388730732592) (lf 8781532967083465801750) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797335) (lf 1035930175722176523) (lf 2214797335) (lf 2214797335)) (node (lf 16510238886) (lf 8855392017465150701620) (lf 16510238886) (lf 16510238886)) (node (lf 14564384921) (lf 1130512369932877872) (lf 14564384921) (lf 14564384921)) (node (lf 1121531563521933528) (lf 8781623047872106397734) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (node (lf 4228112407) (lf 6862999526919656341528) (lf 4228112407) (lf 4228112407)) (node (lf 12027736550504854511622) (lf 8855464092651374805076) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 125909316706469) (lf 6124985642184786214924) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980976582794) (lf 3514795) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15503581351) (lf 8855211860285916020764) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947084) (lf 1130491476527284232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164705535475786) (lf 7305631310497920057364) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 46731190542357) (lf 83571944275992) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 8855274919476792344620) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1130514567479771162) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 6125039693076896153626) (lf 811091) (lf 811091))) (node (node (lf 84122774184073) (lf 123159530496084) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 1026919678201331764) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 1130525565414785092) (lf 52232909840411) (lf 52232909840411)) (node (lf 7986864191) (lf 8191246178216592326704) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 11074084997) (lf 11074084997)) (node (lf 15100813471) (lf 837753100688637976) (lf 15100813471) (lf 15100813471)) (node (lf 15638077639) (lf 8486529212276024311894) (lf 15638077639) (lf 15638077639)) (node (lf 108203214782563847118798918) (lf 8781325796003048243212) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433739) (lf 3457387) (lf 1433739) (lf 1433739)) (node (lf 7046733833) (lf 8486340029205837201436) (lf 7046733833) (lf 7046733833)) (node (lf 6376005711) (lf 1130488178260787212) (lf 6376005711) (lf 6376005711)) (node (lf 16175177933) (lf 7674728321559367811092) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136316053) (lf 1116978478823964700) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 94565114265644) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 1130534359092019232) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8781623041275036631066) (lf 1859795) (lf 1859795))) (node (node (lf 32437539397651) (lf 125353654517850) (lf 32437539397651) (lf 32437539397651)) (node (lf 1432179320012783646) (lf 963872580879171642) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101304989) (lf 1130534362313244752) (lf 15101304989) (lf 15101304989)) (node (lf 3252619) (lf 1044953867785797694) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 3211591) (lf 1630343) (lf 1630343)) (node (lf 11476967587) (lf 963853889181499416) (lf 11476967587) (lf 11476967587)) (node (lf 972891882010476680) (lf 1080990361923141722) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9076870068535266394310) (lf 7969732107153134878732) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604689) (lf 3408249) (lf 3288604689) (lf 3288604689)) (node (lf 6862972516324592599178) (lf 963856089278496796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 1130494775867523092) (lf 16040714439) (lf 16040714439)) (node (lf 131957436235982) (lf 6494019608349008805910) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10256777031044749778950) (lf 954862086377865268) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1466515) (lf 1008908583192444980) (lf 1466515) (lf 1466515)) (node (lf 9076770979996205891734) (lf 1130517866820010022) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974951) (lf 7969759141945038684196) (lf 974951) (lf 974951))) (node (node (lf 1286173) (lf 1117018061242564708) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 954875278302806092) (lf 15235326147) (lf 15235326147)) (node (lf 122609909481630) (lf 8781316786604770230280) (lf 122609909481630) (lf 122609909481630)) (node (lf 3326221) (lf 8560289158177139441734) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990879889489084564) (lf 8855139800492854706200) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369674949) (lf 9150666036628746534988) (lf 15369674949) (lf 15369674949)) (node (lf 15504023779) (lf 7969786148149640167432) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 1080947480969691160) (lf 125905692565637) (lf 125905692565637)) (node (lf 112163810721930) (lf 9150666050922397696102) (lf 112163810721930) (lf 112163810721930)) (node (lf 15638257893) (lf 8781325800401094754324) (lf 15638257893) (lf 15638257893))) (node (node (lf 10134659219) (lf 774702708119928856) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 1008905284120641580) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 1130522263792844822) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 7674755344256643710998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893719) (lf 1080966174479351866) (lf 5972893719) (lf 5972893719)) (node (lf 135251876954262) (lf 963869283418030132) (lf 135251876954262) (lf 135251876954262)) (node (lf 123709622493337) (lf 1130525564072607792) (lf 123709622493337) (lf 123709622493337)) (node (lf 892989) (lf 8781442906086034505770) (lf 892989) (lf 892989)))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 10805829783) (lf 810731501850624024) (lf 10805829783) (lf 10805829783)) (node (lf 15503777987) (lf 1080980466318524500) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 7231790286609372577804) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 647185) (lf 3457381) (lf 647185) (lf 647185)) (node (lf 2617548809) (lf 7822230220953321111580) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082829) (lf 137997836599304) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 8560009907512451268628) (lf 1941613) (lf 1941613))) (node (node (lf 83418980732527781374738436) (lf 1116976279800709144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 8486421102795223040044) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632900) (lf 1130531060154433562) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023669) (lf 7969714100451206758426) (lf 2023669) (lf 2023669))) (node (node (lf 119307280507017) (lf 116557561544788) (lf 119307280507017) (lf 119307280507017)) (node (lf 137451504287898) (lf 9150620987438333214772) (lf 137451504287898) (lf 137451504287898)) (node (lf 12765570287955624935450) (lf 1130525565549002822) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014640652350) (lf 8560226095687728234544) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13221601413) (lf 3162431) (lf 13221601413) (lf 13221601413)) (node (lf 15100813469) (lf 8486421091800106762264) (lf 15100813469) (lf 15100813469)) (node (lf 15637995657) (lf 9150621006130030886998) (lf 15637995657) (lf 15637995657)) (node (lf 135805726957799) (lf 6493947545257412608012) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695879) (lf 3342703) (lf 1695879) (lf 1695879)) (node (lf 860169) (lf 1008918477186629660) (lf 860169) (lf 860169)) (node (lf 7449731147) (lf 1130496974353940492) (lf 7449731147) (lf 7449731147)) (node (lf 15906480301) (lf 8191291198819703324692) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283269) (lf 918828891312324652) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686381) (lf 123156845903916) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1130512369127571492) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 7453250305681208459296) (lf 991349) (lf 991349))) (node (node (lf 50031738707987) (lf 131950724382810) (lf 50031738707987) (lf 50031738707987)) (node (lf 2097312) (lf 102261695660090) (lf 2097312) (lf 2097312)) (node (lf 1008927826794610844) (lf 1130534362850115672) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3449251) (lf 8781587035567761784900) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10268778629) (lf 3342663) (lf 10268778629) (lf 10268778629)) (node (lf 12013854883) (lf 8855401009271242670104) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766004360) (lf 125359358820452) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9076870068535266164902) (lf 7969786150348663422988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 3506553) (lf 10805715085) (lf 10805715085)) (node (lf 837765199679471754) (lf 1035951070067343388) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271052884099148) (lf 1130512368053829652) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1080995317645164718) (lf 792716001950433302) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10671562903) (lf 123157383045172) (lf 10671562903) (lf 10671562903)) (node (lf 4094074917) (lf 9150422829054728552500) (lf 4094074917) (lf 4094074917)) (node (lf 48934106603545) (lf 1130534359494672422) (lf 48934106603545) (lf 48934106603545)) (node (lf 2040055) (lf 8191237164420267802660) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521691) (lf 1080990363735162982) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235375299) (lf 963882477557563468) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 6051225685288554807304) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260687) (lf 8191327257303536304202) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 7527046284777389129752) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 9150548947436481200212) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8560262102494514708488) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3440987) (lf 112711552868493) (lf 112711552868493)) (node (lf 1026915284114751620) (lf 6862963500321660567580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140427) (lf 138000521404464) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905372803301) (lf 7305604288900155785236) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403111059) (lf 954846693215076376) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907620) (lf 8855247897879028072492) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1130491477735243802) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 8560226081394077073430) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1677893641) (lf 123158993625164) (lf 1677893641) (lf 1677893641)) (node (lf 991257) (lf 98963160776756) (lf 991257) (lf 991257)) (node (lf 15101272217) (lf 138001997414462) (lf 15101272217) (lf 15101272217)) (node (lf 2056429) (lf 8560199070791429079082) (lf 2056429) (lf 2056429)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 4630585349) (lf 4630585349)) (node (lf 14966579351) (lf 810731502924365848) (lf 14966579351) (lf 14966579351)) (node (lf 118211393151171) (lf 1035945568885227606) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041038983332) (lf 7969660049559096819724) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 647215) (lf 3408231) (lf 647215) (lf 647215)) (node (lf 319497) (lf 8486313007608072929308) (lf 319497) (lf 319497)) (node (lf 8117504253868195217548) (lf 1103500665089097736) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742765) (lf 6493992585651732906004) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339626131) (lf 918820095219302428) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 7896161321232462676012) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785989) (lf 1130500274231050272) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007219) (lf 8560054946807259938842) (lf 2007219) (lf 2007219))) (node (node (lf 720660063086346376) (lf 123159664312331) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094124077) (lf 918836584605384762) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 1130517869235929162) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 8781650074967428808752) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7231862348606289805445) (lf 3309887) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15100813457) (lf 7896161310237346398232) (lf 15100813457) (lf 15100813457)) (node (lf 15638143173) (lf 15033253978) (lf 15638143173) (lf 15638143173)) (node (lf 128108608413863) (lf 6051252709085342334988) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574581133446) (lf 3457393) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 58827831894059) (lf 8855355975473992138780) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 1130514566540247052) (lf 14027448523) (lf 14027448523)) (node (lf 7584211047) (lf 8560262109091584475156) (lf 7584211047) (lf 7584211047))) (node (node (lf 7822230218758660702340) (lf 1026915282369413164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 8855464070661142249516) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1130531060825522212) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 8560226086891635212320) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957989897410068490) (lf 15033491562) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1026922976736215098) (lf 4765294659) (lf 4765294659)) (node (lf 12913148743045081579550) (lf 1130534363923857512) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211529) (lf 8560199086184591867974) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106507) (lf 3342667) (lf 106507) (lf 106507)) (node (lf 8338730055520019054755) (lf 1116976278525394968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1080990369439416422) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755045) (lf 8560199054298754662412) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456905) (lf 3391869) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131661) (lf 1026906484061798428) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513271052884099088) (lf 1130531059751780372) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129856946225) (lf 7969786155846221561878) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429708439) (lf 98965375500340) (lf 14429708439) (lf 14429708439)) (node (lf 99517816152213) (lf 918833287144243252) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 1130512369530224682) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 7305676356389798494246) (lf 2039929) (lf 2039929))) (node (node (lf 85837127537679366701088780) (lf 136348770959466) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940565911115702338) (lf 1026943874033811532) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123709622460577) (lf 7969732104954111623176) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195157) (lf 8560262142076933308496) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286727) (lf 3293463) (lf 8781695132953935151192) (lf 286727)) (node (lf 88521223397517) (lf 7526974227183351070744) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295802051) (lf 1026932872340865100) (lf 14295802051) (lf 14295802051)) (node (lf 9445746397716005126304) (lf 7969741112153366380552) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1269899) (lf 3260753) (lf 1269899) (lf 1269899)) (node (lf 6778429477) (lf 1117015863091724312) (lf 6778429477) (lf 6778429477)) (node (lf 99740291233317385855918090) (lf 8855473108646722584676) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642341) (lf 8781623033578455236620) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055082509) (lf 1116978477548781596) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 1130494776001740822) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 1071939182068744214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 102263910252602) (lf 1677910037) (lf 1677910037)) (node (lf 12013854871) (lf 1008922876843819060) (lf 12013854871) (lf 12013854871)) (node (lf 136904298930391) (lf 1130531061228175402) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302812360920) (lf 8560199068592405823526) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1204363) (lf 3227943) (lf 1204363) (lf 1204363)) (node (lf 2080595991) (lf 774702705905336344) (lf 2080595991) (lf 2080595991)) (node (lf 12027664488512300269574) (lf 123159530258516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 107598678076773038304280612) (lf 5682263784414951669772) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 6346382602072256233604) (lf 3293535) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10847144907794593103878) (lf 8412490002516081475612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458688525) (lf 1130480481410842632) (lf 51132458688525) (lf 51132458688525)) (node (lf 59930564976683) (lf 6051252713483388846100) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7748434236364146507923) (lf 123155503996952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 8412553061706957799468) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 137999044558874) (lf 14295916739) (lf 14295916739)) (node (lf 9445818463007429755056) (lf 8560289131788860375062) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5972959257) (lf 1080976070084001868) (lf 5972959257) (lf 5972959257)) (node (lf 33539064422427) (lf 123157382774836) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189211) (lf 138004279394366) (lf 52233044189211) (lf 52233044189211)) (node (lf 1941725) (lf 972874282441359408) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 4630814725) (lf 4630814725)) (node (lf 1297054836638023696) (lf 7896044216647034552344) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15637995717) (lf 123159664476246) (lf 15637995717) (lf 15637995717)) (node (lf 61029808365639) (lf 7453160222693544607756) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433745) (lf 3359083) (lf 1433745) (lf 1433745)) (node (lf 7046832165) (lf 7822257242551085383708) (lf 7046832165) (lf 7046832165)) (node (lf 1695823) (lf 1103463281961631756) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 8781442893991406600212) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108525703317) (lf 1035913683047514123) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 1008923975818592300) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1130522264463933472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056419) (lf 8560226083593100328986) (lf 2056419) (lf 2056419))) (node (node (lf 972865490711117960) (lf 1117010364661170262) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11658617006051033448476) (lf 954865382698156090) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6241755165) (lf 1130522267685158992) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 972891874627551294) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 3227973) (lf 1122439) (lf 1122439)) (node (lf 3422904355) (lf 954846691000483864) (lf 3422904355) (lf 3422904355)) (node (lf 15638077577) (lf 1080989262411497562) (lf 15638077577) (lf 15638077577)) (node (lf 135805726941351) (lf 7969714092754625363980) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731785) (lf 3473779) (lf 2214731785) (lf 2214731785)) (node (lf 96218878664867) (lf 8855392004271011168284) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 1130485979774369812) (lf 14966972619) (lf 14966972619)) (node (lf 110620845065368920025317422) (lf 8559982887014198624278) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10256524826167014998022) (lf 1116987274916986924) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170899) (lf 9150666019036560490540) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1130511269750145062) (lf 122609976533143) (lf 122609976533143)) (node (lf 991351) (lf 6494001601647080685604) (lf 991351) (lf 991351))) (node (node (lf 837756402579759242) (lf 1035953265466703883) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 13356277955) (lf 9150666026733141884986) (lf 13356277955) (lf 13356277955)) (node (lf 123160269340830) (lf 5682263782215928414216) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195149) (lf 8781587036667273412678) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 88521223348365) (lf 1008892088638734360) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182403) (lf 9150621000632472748108) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 7305676339897124077576) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 3424597) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229436579) (lf 1035911484293300248) (lf 125906229436579) (lf 125906229436579)) (node (lf 927853687049044106) (lf 9150666049822886068324) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13282196226605860044900) (lf 7674521155976508391444) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307602444) (lf 7822230229749414133804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132506252353741) (lf 1130512368188047382) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7674737329858134196246) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48930482233367) (lf 1035930178205564986) (lf 48930482233367) (lf 48930482233367)) (node (lf 16510238870) (lf 9150539922645040398388) (lf 16510238870) (lf 16510238870)) (node (lf 136903762043033) (lf 1130514568956166192) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058410180968664) (lf 8781650069469870669862) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 6375596055) (lf 7527082313574408159256) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 1035944469642133588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132901) (lf 6272559594774731063308) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7527046286980775231620) (lf 3375461) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1035923583015338118) (lf 9150359765465805717532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 1130493675550572552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164705535475754) (lf 7453205263087864905748) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 46732801155093) (lf 83569997447179) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 9150422824656682041388) (lf 3154468903) (lf 3154468903)) (node (lf 963886882651390098) (lf 1130517866014703642) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 811059) (lf 6272613645666841002010) (lf 811059) (lf 811059))) (node (node (lf 119307280507029) (lf 123159530528852) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584834534455804051482) (lf 8855464075059188760628) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 50033349713947) (lf 1130534361507938372) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986733119) (lf 8560181059691454447664) (lf 7986733119) (lf 7986733119)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 10805813401) (lf 9150422813661565763608) (lf 10805813401) (lf 10805813401)) (node (lf 14027382921) (lf 9150611998930776129622) (lf 14027382921) (lf 14027382921)) (node (lf 108203214782563847118798886) (lf 6051225687487578062860) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695883) (lf 3506539) (lf 1695883) (lf 1695883)) (node (lf 401417) (lf 837755299711893532) (lf 401417) (lf 401417)) (node (lf 7449747535) (lf 1130491476795719692) (lf 7449747535) (lf 7449747535)) (node (lf 16175177901) (lf 8560181044298291658772) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339626117) (lf 810742500255236140) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 1080958476085837868) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721043) (lf 1130494776941264932) (lf 52232775721043) (lf 52232775721043)) (node (lf 1859763) (lf 8560289133987883630618) (lf 1859763) (lf 1859763))) (node (node (lf 50029725442067) (lf 126452897726554) (lf 50029725442067) (lf 50029725442067)) (node (lf 17248428193) (lf 1008923976758116410) (lf 17248428193) (lf 17248428193)) (node (lf 14832804045) (lf 1130525566756962392) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 1071975465952673854) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 12013838499) (lf 1008923974476415000) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476048404616) (lf 131948912394330) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266394278) (lf 8191093036038052151308) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 3424633) (lf 5436088337) (lf 5436088337)) (node (lf 783720904639398026) (lf 123155772031004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 1130496974890811412) (lf 16040845519) (lf 16040845519)) (node (lf 131957436235950) (lf 7674611229068567592982) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10256777031044682629126) (lf 963869285632622644) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 8486340042399976734772) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 1130522264866586662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 7969786163542802956324) (lf 974935) (lf 974935))) (node (node (lf 18143888236565) (lf 126450951569419) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 8855392030659290234956) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 7969669054559328321544) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162383) (lf 8781650087062056714310) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1138821) (lf 1138821)) (node (lf 990879889489084556) (lf 9150287705672744402968) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295801989) (lf 1008923978502946900) (lf 14295801989) (lf 14295801989)) (node (lf 15369789635) (lf 8560081958509419560968) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017453136398098442) (lf 3342681) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 125906229436549) (lf 1116976278525526040) (lf 125906229436549) (lf 125906229436549)) (node (lf 113263322349706) (lf 1117024657037197418) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905372803303) (lf 6051225691885624573972) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 810731505138958360) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 8412526040109193527340) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 1130525562327777302) (lf 15101206673) (lf 15101206673)) (node (lf 132507057856689) (lf 8560199059796312801302) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18143619751945) (lf 1116994971498381370) (lf 18143619751945) (lf 18143619751945)) (node (lf 434201) (lf 8855401024664405458996) (lf 434201) (lf 434201)) (node (lf 16711885013) (lf 1130531061630828592) (lf 16711885013) (lf 16711885013)) (node (lf 761917) (lf 8560181056392919564330) (lf 761917) (lf 761917)))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 14966595743) (lf 1008905282778464280) (lf 14966595743) (lf 14966595743)) (node (lf 14430101703) (lf 1117009263874359380) (lf 14430101703) (lf 14430101703)) (node (lf 9003074085041039229092) (lf 7305577262904345001996) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 253963) (lf 3506533) (lf 253963) (lf 253963)) (node (lf 401447) (lf 7896017197248293535772) (lf 401447) (lf 401447)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194667) (lf 8781370836397368541204) (lf 7584194667) (lf 7584194667))) (node (node (lf 86321931657363) (lf 774704907143184412) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 918828889097732140) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 1130534358689366042) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056437) (lf 8560009910810986151962) (lf 2056437) (lf 2056437))) (node (node (lf 88520954912905) (lf 1080980468130512980) (lf 88520954912905) (lf 88520954912905)) (node (lf 137451504222362) (lf 1080962874132480052) (lf 137451504222362) (lf 137451504222362)) (node (lf 12765561280206010400794) (lf 1044943973053694022) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210014640521278) (lf 8191327243009885143088) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 11074183301) (lf 3211583) (lf 11074183301) (lf 11074183301)) (node (lf 10805780625) (lf 918817893981454360) (lf 10805780625) (lf 10805780625)) (node (lf 14564335813) (lf 1080981565830152278) (lf 14564335813) (lf 14564335813)) (node (lf 131407277777095) (lf 7305604284502109274124) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433759) (lf 3375473) (lf 1433759) (lf 1433759)) (node (lf 10920940892388130586632) (lf 8412634117704157593628) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 6375989319) (lf 1130500272888872972) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 8560226080294565445652) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 954857688331354156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833297) (lf 1080987067414872108) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 1130514568150859812) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 8560081971703559094304) (lf 958565) (lf 958565))) (node (node (lf 85231410240267290920763402) (lf 136348770959450) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17181311136) (lf 1080966172667232314) (lf 17181311136) (lf 17181311136)) (node (lf 1826911) (lf 1130531064717836382) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8560289157077627813956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10268844169) (lf 3162443) (lf 10268844169) (lf 10268844169)) (node (lf 15235080355) (lf 9150548914451132366872) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1080989269927788644) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 8781442889593360089100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3187075) (lf 11879456909) (lf 11879456909)) (node (lf 1417261) (lf 123155772162076) (lf 1417261) (lf 1417261)) (node (lf 1513254010252525584) (lf 1130514567077117972) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 131407076245678) (lf 7231916392896497319958) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14429659287) (lf 1026919680415924276) (lf 14429659287) (lf 14429659287)) (node (lf 4094074901) (lf 918833286070501428) (lf 4094074901) (lf 4094074901)) (node (lf 66526426882073) (lf 1130500274902138922) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 8560262117887677497380) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 1117019159478976523) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 8855401037858544992332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 6125057697579801018376) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293455) (lf 8560262138778398425162) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138823) (lf 3211553) (lf 1138823) (lf 1138823)) (node (lf 2214846491) (lf 7822194189957278826520) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 123159530127444) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 8781623031379431981064) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3473755) (lf 95118293049477) (lf 95118293049477)) (node (lf 1026919682161262724) (lf 7527046286976412385308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162635) (lf 16845283390) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175145189) (lf 7453178241490100633620) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013723795) (lf 963853892469833752) (lf 12013723795) (lf 12013723795)) (node (lf 1062946280693907596) (lf 9150395803058917769260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 1130493676758532122) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 8781587010278994346006) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 48929945329673) (lf 123158993657932) (lf 48929945329673) (lf 48929945329673)) (node (lf 171531867422744) (lf 1080962874132348980) (lf 171531867422744) (lf 171531867422744)) (node (lf 136904298930329) (lf 138002265882686) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056413) (lf 8560226092389193351210) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1409392645) (lf 3440941) (lf 1409392645) (lf 1409392645)) (node (lf 999887088878043286) (lf 8855247886883911794712) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127008023109831) (lf 117654858448982) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 3424615) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 860199) (lf 810733701947621404) (lf 860199) (lf 860199)) (node (lf 8707800064226900869260) (lf 1130522262853320712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 8781388850795878055956) (lf 7584194661) (lf 7584194661))) (node (node (lf 117108525670547) (lf 954848892238331932) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 1008922876306948140) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785941) (lf 137999447212064) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056439) (lf 8781415875692177211418) (lf 2056439) (lf 2056439))) (node (node (lf 7969714099905612644488) (lf 123159664746582) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124061) (lf 8486421110491804434490) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 1130522267282505802) (lf 6241869901) (lf 6241869901)) (node (lf 17248952545) (lf 936856480001851454) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 8264866511433774596240) (lf 954846689926742040) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14564237449) (lf 131956428636250) (lf 14564237449) (lf 14564237449)) (node (lf 131407143526599) (lf 6125039685380314759180) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 9150503880653881835548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 1130517865075179532) (lf 14027448519) (lf 14027448519)) (node (lf 7584210991) (lf 8781623037976501747732) (lf 7584210991) (lf 7584210991))) (node (node (lf 7822230220957683957892) (lf 1035922479140667403) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1130534359360454692) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 8191327234213792120864) (lf 2007269) (lf 2007269))) (node (node (lf 102815008792731) (lf 15033524330) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 9150611983537613340730) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 5460866824533992112136) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227913) (lf 8781560015069509140550) (lf 3227913) (lf 3227913)))) (node (node (node (lf 221195) (lf 3490125) (lf 221195) (lf 221195)) (node (lf 1351717) (lf 1026943870544150552) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1117019166458445926) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274597) (lf 8560226075896518934540) (lf 7047274597) (lf 7047274597))) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (node (lf 59926672416811) (lf 8855464061865049227292) (lf 59926672416811) (lf 59926672416811)) (node (lf 1513271052884082704) (lf 1130534358286712852) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 62129856913489) (lf 8560081966206000955414) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7895918115861830975622) (lf 1080962875944468532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134152566751396) (lf 8855355988668131672116) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564384981) (lf 1130514568553513002) (lf 14564384981) (lf 14564384981)) (node (lf 8121147481) (lf 8560054953404329705510) (lf 8121147481) (lf 8121147481))) (node (node (lf 85837127663781805736280084) (lf 1117024658312331376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953868503918561476612) (lf 1035951073288568908) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 141302345375905) (lf 8560027915313891016712) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162391) (lf 8781623070961850581072) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p36953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ce39b874b070120de12083d48f9f20dc00a88a90f9d45c63cc88ed11fe23f28b7c0bf215342a40394cad995a340c0d28ca8995b064c0c78cac9a8f34546a3818b197d439e06280d121cd45b61f08426a2d71e6c8b4c1ab07a9459e19f84e322cb1c54379489b91fe226a477c8f111dd1fde3fb80bea2c7349c1508d0c911b23fc44651618f360f528afc4971b3d457617a8d78a2b7367c26a8da8a2b3021c3c882f305e200b406b9094a2af1e6c1e942a184720a82869c0870f22434a8aac0870f2200dc01c8cd919e6434e08b820b03d1421607a90d299d7062c0c28ceb21963322484c90b121242128a9cd230d5234b284fc0fb213d432607d90c88bcf179c6555151821e44b28a7c4e301b9453627785e8a25f135c269912ea2970b146a7510f81e6443a852c0c5019642928a4d149229633240f78ccca29707ec0f88ce8a29333ac68e81f7199d44e6033879b0f3a01e406480ff0dee1bcc86dc6990e4d211637786f70df2131c42246e5a1b6018c3fa8829017e1b941535127a272449c66a514781e601e28a2cd7f20ba35f28a1c493096a126401b8092a283099432582a6a27f23a4413513d9a1233bc658913b830a059a89cc30705fa354289bc8e90fbd44d63548d6aa267062c121513189aa1364897cd6b20ba35a2896c061017e437c0b7512b8a9a155c2f68d70909f242c42744b5811641742498cdb096a36ca894c553187d449e17c8cd0a24b35ac3258db0a24723e43f350239a4234b4325905d1a552386399879920462382417c7ef105e02fc0e982e48f6f1edc3cc902312111f663ab8627115e1f6448487b6a243403c457511f9b6643cc6e4511d80a6029a88dc8f91061446612a83d8a1e713ac8795117a05a0f6288ac21f03e202fc04991138fde23dc3f2511180aa02aa887c0850092029a886c7910db62f82885c79118da2f8c0e88b04a2131e7c024804b043142c626e90b0a20f135426c8db0a20b21d43e9c0bf0fa61fe23e6c7cd22071fcc05f5101817e10a43f990ff91d221ba87ec3e1085142c604290b0a1f70f842ab842ea1f3192c21450f7805a0bd287ad0cb1a7943ce2b385eca1e3135426c90ef9b1e41746c650ed8d520f842d684888543021c15050eba0ba36d2874c80302cd211642280bea1cf012c03c50e5a1be02fa871d0dd017d43864748802a1bf200c47487f2a1bb1fd486dd05102cd21163fb834d0fa31f4442250d9859e32aa86bc6a91a21435603f80811a45434e042820f2149434651e86db147d433e47b87fea15342a43ed481191a62042023c263010212e425a8daf1b8a011c1ef8014a19b089c0b350cb840e42e2864c1b100f1431e3cd83d8a18b019c03c50c391f2203281ac49920ba12dc25a8dbb1b5e373403284cb07ba42fc6ed84e70bda153481a50c191ee21aa85fc4cb00ca08ac3e3c0bf0fde1f1c44084f6a13f1e6c84f50bd848602fc85dd0a9103942e63c890b7810e079a853d0a703e2021467250b58e961cfc034806b072142ce40288d310511ff63ff88f70fb504ce1218133103e23e43fe50b1896a124a823c08b208d42be3e8882aa1572434464c8ff11910a863c890aa85370a6c00d82a0a15b021c855c11d03d542a647b87eea14f07b40f781f119fe3394852c051014d428e26b84d3214336ec82e8dc491bb1c2c3ebc7d711b9427e07e83d8a13b0af46ba509b8f3a1d1c39b804d009e18ea808c7670f6a243e808878291af007401882988fab242448787d90faa235c45f870b056e193a84cc0fb00f1425e27984baa12b1e44849c08703d542462238ddca11f13ac2f6508d8e961cfc1c8508b8ef605dc1b5838ea1131d8420885cf0a8509d613a82770ea541b62e9906ca10f05dc1c8409b813613120ffc1d103fd42163b387b6a1070514840c76306c20e0283fc77520f141f61378032a0f71d8429285830ba2051c2a250798f7a41de3ae878a91cb23943994817902e223e478888ea0eb040c1ec46978eba1a5c3b887889133242c44c50738b9a085a424c8f1109141c61ac835101b941be13d834305dd41b6129809b042d41ae3a38739204d41a61a082eea0cf173c368841b097541963d987091212242c46b50638ebe18d43d38542a0c3159c2b08126a0bf019c07e8078891f0fbc247505d811613941f78496a0b71d8c1bf5059822a055a82bc157005a0a7a1dcc7910771215647b8854a0ab032406c825ea0a721c4828c8d31009413e1b1837ea09b033c06a8032a0971d5c31590498f3222cc478890084df09bc1388752a08f139c24b50458e3a1c9c19f84ef01b9410e08d852ea08308dc2f2478f8f7a1e3a81fc0fb046a06c412f503d835640ee08a8158a073172c26250378eba1e3a81ac42709ee40ce435903191ee2202817c139051600ca2ffc33f0de9123e04584e5091d17ee2ff85fb0f5117d62fa85ef0f51179e65c85ad1981178e2f380d90bc540b611b85f7205713842f4473b8a5614b43a8873b06fe40a614b828f0065409e2e987a8a04b16fc23e86bb0b621e6444c9023921623ea810c27305d9407e35d847d0d61407647688b191fe22c280dc30920331e6442088df1205405e3a4873b0daa172c3d445db8ea21d0c11c838e8b73176c2dc84d50f6540562df847d0b6d404e281851701b94046475900f92162422806cc290ae63122805c5270a5200ca3c1c7550f05) (ReplayFast.packedGroup 6 0x35746cb80e70e1e1f4c2668d908fa746c40fa91e300fe0b3410e805f0fa647828f1cd25231234d28cdd19b1a79478606c80d703ea1bcc37c91c9046a47546ae8d970e1e13f46c84d5d81b2035c37986f70f3e1d1c39f879b0f22462438a86731aba181c82e8d471b86361c2d691df87562f426a7c1f50572353a8edc4d309ae367c82e8d9c859b07d416683350652353e6c591890582369a166c1f51aca0cc41958d611ac646246a38d73059a353a0fac1f5237b46f419b83391ac946f66ba83351b5107d68ed91c9046a475406b80cb0f2207d46ba8d4d1b52376c8de8d8905ea09b415a8d5ea37b46c469b807f043a017c85180bf0fe223e4418880d01b2031406583ab04ca0b7c17b90a703ae076c00185ad1b8a41742498dbb0932445467290b1217e37320fad1db23aa46c40fa8d711b4a34cc8de8d850756477c26a84d921d743ac6e051dfa37a361413291b11a6601fc10e80d90196017c05f87f10fe623e4474883110de0b943548dc120ba125c6da83db21f146f606b80cb0f220bd48aec26d056a356a0fad1c9046a1e6c0fa83d6971716b46c741f589b6476c8d8821d01b2032c02f81f519d234848ae90d51a46454c05f86a920ba125c3f99023171634aa8aed1b12287351c15a8d1e83eb472411a81f50f6234fa0fac4db23b6087402f807f017e07d43f788f70fca1ec403f80d701961e446bc82f123160bdc8de8cd89acf1ec46bc41f589b6476c10e805f00fe02fc3f988e910de1fc447c8879106220343f788f70fca472411a80d9019607d482e8493092e12641ed915d07d213cc85891df1ace478466d81f12285359e03f8d6719a600f40f88092a3c3017c87c51df80be34e487c8d40a2bb472411a80cb01b2136c10e805f00fe02fc3f888f9101a20c443c81f5092612643f788f711021ec427b8da083eb01fc26d821d0f2247643d88d6522ba327c6cf85ad0d522f54170848709120e9c1d687ab03e947663c891d91a7d47763548bd4a3b7472411a91d52362035c3c880e701d203840758d1d1a7e35246a68d3d199e35148c590b11a7647666a183ab0d5216b45ea51d781d203ac68587151a2547268e482bd1a0d07d6364801107c60f9447081f503b147563a5873f047a0e525c5c3db1715462606c80d72311474e1248b94a333135426c9198a3a31aa46bc51cf846e34fa471c8ff11c61cca8e6c2f705bd472e69982371a3947260b1908ca38f0b246a750c78482431a8e2c3ab0799470e087807f237e075a8aec0d701961e44130826522b9470625c80a8a37f203447c881f048946f601b81f1012146ee6c48d471abd46e637b8d98a36f017c03951b5a34a36c24dec79f0e7e1e6c3a4808100fa020c66a8d7f228a417485885570ade181c4de51b386620c9c6c551b1846645828d7c0d901ae134426a8db51bb646b633486f6a3571aa46e050d3806e00e466990d319d946a602f803d00e5469e19c8d88a34b142c24951a38cd2467c6aa82cd1b71468631f82aea33f036406b86590ded467626d90a2a337352c3888d4ca333350c82e8d40a32f234c42d50bb817e42ec12351958e221bba8c9c33f0ded463e8c78d369a8f09b46a3519190de109a2aec069047a15740bf518f875636228c6c4971b1d219e474886690eb217c43a518b810a1e4418982f0a3131c443795113a22602fa8c3c7f1017d461605f84fd20621fba8c1c33f0e3946066bb83ab1b1545fe0448d30a2fb10248144d478f22022418882f2995b32b46a3517b80ae45e61358298a2ef0eac0eb517580be0384048807322d744dc3f45149821e059a88ec08105bd436637487470e7e1e6c3ce90d8833f067c0c98ce6a1b319b426f871ca1330cec17a4d318f2245d20f3d0e11041065e043879103ce1e7c84a811704360234150819699d310f45cec2a10b131d2c39f838e832f33ac67381971a0510f6698843d0b1233a45ce8cab00ce012c84c443d887a34942c48ce91a6206dc86c4d31887a431a5cec43d059e349221ec58919d21d2c39f843d00ce012c07e8079035a0e3a21ec43d19552e2e474892f90de10a221ec74b0e7e0e3c3a5873f0f161624674916b022a01a4693805f0f361e445c58a4d125e24c41e483cb125a0f5416482d5020208d468f8d3502fe037402b826b0a9a131c826843d055e0f6c695863f0cb210bc69b886f0f6223a469987f3205a02fc0758d2e97171d2c39f838d0b1233a48b5811500d2349c3cd83d505920b540d482351a3e34d4698817f04d615741578d330cb21ec469b492d8e961cfc1c647ed9116217c3f6478b867a0e322c4c92d0f3616241cc878b17160f643cf8129125a16241cc878b171608541bc8d1f173a167c5ca914915ed2e560428b94973b1e7c10a89fd160e45245cac0f7062e44725c5c74b0e7e06cc1c7478b82521e7c39b873f0f361d242a2878b186e04c4583824f04291626094874b0e6e0e04496879f0f361d248bb8bb90b1215146988b8b0f0214cc69a8ba71a52116412d860a8b132e742c48d330b3a16342f145898bb22e9c2c48b94a2ef2e7439b873f0f361e2c2c7859f172a178c2ec8d328fa71f4c445517584e60d0417a492d825245cc39b873f0f3645d41cb839906f224b454b8d1f20fe1e242348cab057a0b3c6908d25067a09ac34d82aea2eb1cdc39f879b147a06740d0839d195634c45dc84690f11)) (q (ReplayFast.packedGroup 6 0x45fc86a821d00be1fbc3f888f711f21f6c40681d90006043c68181a300e503460e6828123d246948d881f522fe435410e805f03aa03448eac0bf231335e41998da8847f46c411f40d1850208743f788f7103a03442eb91cf218f44cc8c440d18fe623a440187ef11ee20748768281043a431c89990ed23d207d406c80d701a2032c68b85ad23d63442876c28123d246948d881f522fe435410e805f02c646246bc8da9066602fc3f888f910f2457c8768d9ea2bf46c40fa917f21aa47a410e805f050246946d48d79066602fc06c80d701a2032c8f541cd8502469421191b103ea45fc86a873f0e9207440e68589048208d411b8c9d1a1a15bc6bc8da90aae0ccc61f86a923a9431e10e805f193a340c2ab90c68b1307b414091e9234a0bfc8d881f522fe435410e805f1af236a469f833303de07c405f8cf319b21fc45ca90a511f2354c17b87c91062457a140d1e9234a46c40fa917f21aa087402f91a7017e47dc14082350b11481606c80c501961e7c3ce80a7015a007402a8497097547be8f78d88a3ef47a48d281f501b2035c06880cb23fa47ae8f58496850346c40fa917f21aa47a410e805f234a469c05f87ef11ee207414092051b1247dc69d51f18932124a140d1b103ea45fc86a91e9043a46948d3828123e2481e1d59202a3e334ec0f78cee850348140f68281236207d48bf90d523d2087402f91a5234e02fc3f788f7110203140658d811a7607c466a805123e202a28fac18500e547c624c84f6a3db06140b44d059a12332c68290a5239b098c8e651c180be062c0b44281a36207d48bf90d523d2087402f91a5234e02fc3f788f7103a47b48fe92071b1235fc8f88d3b23ea47dc1f087f111f221e43e487ef11ee218c8f482ff236207d48bf90d5018a032c02f81ed03de2e546778d5100a200ec8e080a91af612642418401039e0a0400a5207a34a47b48fe9205875646c40fa917f21aa47a410e805f234a469c8f1520380be478a900c26904ce47fe36488e0a3fb07d48bf91b123f733a48a98d3689131aa424451c1818a032c8e051f98f6237128fbd1ef23e707d48bf821d23e547d60fa917f1a7646c4691821d19aa07c43d88d8523e708f48998d08a3e308dc8f7c7b11b09469e19891a6a3db47a48d291b103ea45fc86a821d01b2035c06880cb00be125c8f78d89067247b28f7d1e9236207d48bf90d5043a035c068805f066247b605f91eb8fe623a443783db0062017c8d08428a3d3469421181f522fe46c410e84d909ae132c8838d371b12376c6e690b11b5208dc11e8ce50756353468d81f12387062c8e151a588460bfc0fa80d901ae032c03786f3233e1c548d284d1099636f48f3c49707d211ba8d2c2ff01b2035c37987150df21bdc31f81f5233e46c48bf90d5043a032c02f91a505aa361c6e58331017e47943f984f911d21264437849308520f846e151e5910a222c474885f10de1fe421480bf07b60f8419891b9892e35fa8d2c1f5233e43c616a8da6a18f06440b44c9da39e369217fc2ff1b1607d417f80d901ae032c3cd879d193a43c46cc86f3233e46b43938d8d09a246946c74c9d83ea45fc17f8d77066246c469283ab193a435410e80d901ae017c3c880bf0fe223e4406883110f2431c6c6905d1b1e46348d68d990d522f5417282e3090a1eb42d485af001e09a413386c903ae46d61e288e0a31b0cc41d580110026077424082e4a18f46c40fa917f21aa0bfc6bb8331043a017c05f87f311d221bc06c80cb218e365c8da842907b60f848c651b581b2035c31f86412371431e3f988e9100646c417f8d2503ea087402f919f1b32431c69e87b11b2a08f48a48d0aa18f08dc851c7b11b290bfe8d881f522fe435410e80d901ae032c02f82ff0dee1bcc8cf863f0cd2428c19590c7046a08dc8da80bf0fe623a443791cb05a6375c68c90fb0aae370c21783db092d472e1698db8a36b1e6c3ce872701b2032c8e58db509a646d28e5c79b0f3a1c9c06c80cb09ae13448d28dc0a18f0bfc0fa919f218e0b4c6a550a3a18e34fc86391cf05fe07d406c80d70dee19a431f91b122fe435410e805f046a34341668d9d1b4a155c26b910508590bfe86391b103ea45fc86a821d00be0b3485191cf1a7e349c64f8da91af2369411a84db1a1a02fc08787f123aa23e435485ad101a20c443c81dd03b2121c24483ad074e171c3d5801307ca0f8c17f82e0a14707d48bf82cd218e1e6c85184db23960f5a26dc4d509b5472e11b90c703ea45fc16690a32362435410e805f017e1fd4469885b0f62472c8e28d84a14746c40fa917f21aa087402f8d4d231e08dc6ed90a323c702fc3fa919991a6216c1e644dba332136c26c823721d5478682e8dc085ff0bfc47051d5843a476c6cf905d1b3a47262ab912ca2bf07d48bf8d792362435406c80cb00be00ec131801505c20f6c354915ea337062c08788e921d145260c59148a20f441c6dd84d11b8946266d2823d1a1944be3f780be8fa742c46cf42cda3660cac6bc41f58f36472411a83d7239208d43e98d3901ce46c4690807f059a087402f91d51ae244bc05f87ef11ee220406c80d703ea1bcc37c871509fa35b23e9c7d303ea475415c82c11b2a46246eb4d5d81d203ac69e87151a89353e6cb86571b191f4e6a780d901ae07d437986d7239208d48ea91b105720ad4160919b23c6) (q (ReplayFast.packedGroup 6 0x16263a480d1046e1cfc11a84230ade011c07580e903ea45fc06c80d70f221bcc8eb82ff0b1220cc38a91810f9e3652419c7911b4237241d587cf8aae2f322c4c04701d2036406b86f301a208dc07085890f971c5466b8d9521622e2a2c4c0d1008e03640fa919f046e108c07580e1019601bc6e48cdf0b5a36f424984b708dd0bfe6bb87151b01034602380e701c2333c0758d45216207d48bf8d3b01a235343a5873f23b2352411e838e83b3017c01d82630f9e0b92068c04701ce036406b8d5d0de5011e0fa91b101b2035c06880471a5641748d691fc808f034417f91b103ea45fc86a821d01b2035c02f80470f9608d411b90a5234a02fc3f888f9101a20c443c90d7235a20cc0ec90a70b1120ce86b905d239e20cc8ea810f03ba0efc1d583ad193e36946cf86a90912121c00983e307ca171c3d591ff05c120ce68d88331b51435e6878d7d1b3a20ce087880f875607723e5c04701a246c40fa917f21aa087406c80d700be1e44876823d214a457c40787cb20ba20cc853880d11f21fc405f90d722b60eac5ea91c30dc63532853c1d903b6043c1d58d0c9067035c06c81f501a242948d8917f21aa087402f91af106602fa407d15f21da08f402380d1236207d48bf90d5043a036402f87912292429c8d1905d21ae456c08783ab17aa0774371880f233635328d1cdbb1a82441c26781f10969429e8a4915f01ae03640fa80d121da429411e804705fe46c48bf90d5043a031402f80bf0fde1fc447b88f90fb620344188879214e468c82e91d5021e07741d58d3f1b3e062c8f08488a3ab3434688918d0911468e6ce83ab234545268af80d701b207d406890ed214a08f48bf91af2291457e06b80d903ea43b48d6915f0f9543b606881f501b2035c85290ed03ea0bfc06891a5008e46c48bf90d5043a017c8ea80bea3d3017c8f0c00500e547563f888f910f220c440690d5043a47540ed81d90022473c1d58d9d1b5241742448d9ea3ab087406280cb03da473c85391d51b3a34fc82e81ef03e2367c6798cd90d5201442438499015147563c883ab23462f5482e91ab8f6246aa853cd4d1b52429c1d582f703ba003c16f51cfa3de35e28e6c7b11b11136e3fc80be808f034417f91b103ea45fc86a821d01b2035c02f8047046a08dc14090a5039a46941d580bf0fe223e4406883110f2136c67d905d1a0a45dc8e6810f03ad473665291bf8f623702652c5c107561aa42d685af231a0b8c1728485194a1eb41e29200a2ef345c2d68d109a0b376c2d690a099f736ec3d88db489b746c40fa917f21aa035c06c80d1008e429410e805f05fe08dc8d280bf0fde23dc44080cb0de646b437c87151b6a36cc2d684f923e236c2023c0d103ea087406c80d719f608f402390a51a0a431c3e5905d235a456c1d590d72386136a86bcd1b09aa34423e5c23d01a246c40fa917f21aa08746a08d0f0f96062c8df50c7a2fe35f48d691aea14b429419883331b3a46b46d450a5a2fe35e46be91ad234d34160238cfb047a03448d881f522fe435410e80d901ae017c05f87f111f2203441887cb20ba46b44198d0503ae003c08782e521ae346a682ccfb008e20cc3f788f7103a175c10e83ab218e34fa419c7ef11ee20740fa917f23e634ea3e5cd0f1afa36740879176808f33ec11e8d0522be011c26dc4db1a99011e0fa917f01a246bc05e81d103da0bfc8d890d501b2031402f81ef03e2011c26784d5096a344467b8cdd03162e548528d5705ee00ec13182df106623a43ef8072808f07c405e81cf03a21e4485090a719ca132423f847905ee0c5c6e68bc105c6357c023883311d21f2a8d7d14509aa3622682c1f522fe457c6829189a34e4622682ccfb047a457c0e881ed01a20bfc8d881f522fe435410e80c50196017c05f87ef0fe223dc47c881d101a20c443c9149234641746828d4d239e350c8c686a9090a0b8c24c808f05ee02b46674d0583a207b411e82ff236207d48bf90d5043a07bc0f88d050316091a682cce719962e5468251a383da35040f781f119ea336c5ca90a5239a35528a4d1b103ea45fc86a821d00be02fc3f988e9100634ec8a48d08a2bf07b406882ff03ea036406b86f7235a35040f88cdb172a468a876c1f501a2036406b919f235a0b546dc4cfb83ea0bfc06891a522fe07348d890d5043a017c14083ab066202fc67d87ef0fe223dc47c8881101a20c487681d7001e0b948af8db51bb641748d5515f81a2457a8d2c0d901ae46948ce8db5235e47828d2c6f3235a1c546da84cd1b6533ee0f681f522fe03440e6828106620eac8d890d5043a017c05f87ef0fe223dc47c8881106243b48d28db51bb6352482e81ef03e2370467d8ce30d52429417b82e2a34b0a048afc5ad0f624282876c0d105fe07d406c80d7193b1bcc8d686f90e2a13f46d942819b3a369482e81d58b5a367a0e6d1450b5a3612068d1b103ea45fc86a821d00be46948f480d11a6e348c8fb8333017d034614091a503ea45fc3c881cd01a207545ea8d791b52457c11fc6a91b3d07560e680d121da0a0410e81d5047e473c8e18d0c847f0734876823e8b13043c68441d5839a073c2c441cda1da0a048d2842303ea45fc39f8749048208dc64e8d791b52457c686856f0aae367c35485ad187d03460e6828123d246948d881f522fe435410e805f01a2475487691b103ea) (ReplayFast.packedGroup 6 0x1fcc47c88e9101a20c4437918d222236d48d686571ae20b046eb511180be10a23e6c1d50f2202243e640d183aa37046e48da503aa13b46da83e10192033c26480eb01a201fc02f82291b9e361419880bf0fde1fc43f988f711f223a4440883110de10a431f86ef0df213e424c847d093612841718dad19c60bdc8884dcf8f221f36698911483ab373c0ea8345067e0c9406d80cd0b5a08ac03f919b20ba124c858849707b6335c28586ed0c7e468402f84d70f9a24ba66bc0e901c2335a497c05f125d46966bb82b91ac1466e1a2833f047d373e0ea8345067e0c9406d80cd0b5a08fc82e84930932373a8bbc0bf0fde23dc8a4c88109f1373e6e790db9ada42fe15c8d909b9f16248d0423fa226363a0eac5ad008e373c023879f0f361e7486d86f30dee07540458493092e00941f480dd217e13120eac23f03a9444e15c8d6aa1b708fc2d684e91b3d08fe2d68047047e373e27186f322be356627186f30e2a1c3c86d45fd8f22022417a80231b9d08fe023879f0f361e7411f83310bfa022c82e84e90926125c37986f7093200c4012801d07d2356406e45fd847e0cc48a485ad0456034403f805f22ee36f408780eb099a02fc3f787f10fe623dc47c88e911022034418886f03ae466c6de84cd01d6033c06a80c909da36c488985fd05bd08fe2d681d9047e022c2748025092d45262d680d1008e1e743c880692292138c37987151b9e429c6bf8d8f234a03740428cdd063e0bf44a851a58f3641d2853c08b214e124a6e7c79d0f22022417882f501ba09b46e7514980d20344023879f0f361e7411f83312292022c82e84e90926125c06e86f30dee1264018801d07d23566262809d01ee1c9c32c8691053a35648d0cd69233f0ae46c64d598b12356415a8d6ca29316b4115807f00be36f407584cd017e1fbc47b88812292466e37986f92303133407584fca29301fc2d68dbd01d608ac02f84cd017e1fcc474886f0fe223e4418880d0fde23dc44087db00d2011c06780c909da36c488982df0bfa075c0848011000644a621380730a9a06040bf511380be09840098265085246846b545fd83da1e7c3ce82f70bfa029c0568055097517f66de84cd19ba023c27b423f8b5a076468285fd2289034689481d103a601fc02f80d1047e13cc8a48325067e0d0c3e98d7923b6362c070803705fa444c0485149847e138c02386f32292457e0458493092e144c8aec02501b9452611f84e30de61c3c38a85ad21b7363c1698dc2847f034403f879f0f3a452404584e90926125c24c83e9098a023486d83250fa608fc14050db8f3a452404584e909261e7c24b83e9098a009486d514983aa03462d6879107560344011801f004a034c06a82f5237144a66d28791075636140448d310686445617a915d1ae1436e023879b0de6037437b90bf81ee436a853c51301b907d615e8d6a81a316b43c883ab03ea07340448d3106860bd41368d0501a1373e07c83229a0b1e44044834305ea00c4274849681a303446b541f5875616b40e881d300fe011c02f842309ae34140fa84f30206138c4198d7f0f9e022c24980e1006e037424c8093064a444a0fac5ad008e1e7c3ce81d9011613a42498497093200c41f484c503ea03d42c480dd06863602682c4d7084616b403f805f0bfa13cc27188331afe34ec3e7808b0926039c01b8499222a0c9419582ff0de520ce27187470e7e022469883430de61bdc38786728bfb16b4023879f0f3a1e440ec808b09d2124c24b849900620fa4262808d03ea16243e7834305e9162603f823f81d642fa0fac791064a0cac06e82f501ee35da0ecc7911afe0224698834305ea35ac13680d1856a355a023c0d701b246c402380e901c203ac0688d25199a34bc858916523f9034602380eb01c203a40fa80d901ae1e44068823703b212d42c487cb1a0a08fc6d28dc11bb60eac8ee423f9a0a162402380e101d603640ec84b50f22373c5ea85fd0f6208fa2fec5890f22373c06b80d903ea011c07480eb03b21f2c06882351a3637344198bcd0aa637542fe8bd0906707d4068823501ae036402380e901d607643e58dcd1b7608dc4194dcf9a0a035c06c81f5008e03a407581d90f96162407084b501a208dc11a873f0e920eac6868da91b3e1aa46e7856b2252368a6e7c04701d6076468283ab1b42112c6ce4d0581ae03640fa804701d203ac0ec87cb01a208dc5c5d17f239d20ce39f8749089615aa3e5c6f3235a363438a8db28b13011c07080eb01b2076425a80d1046e03a40fa80d70502162468291bf03b2034411b80d701b207d402380e901c203ac2c48d0522fe073414083ab046a20cc3c885ad0d5236d43e58dcf0326092c52647cb808e03ac11b844b1b91162637991ad0f9636ca0ecc0d1046e08d402380eb01c207d48bf873f0f221d24211856f0b1207648e790d707562f545e690ed0d52429c5c550ed9bb6155c68d50d78e921cfc211856f1b4a34346d48da119b2155c858823f187d07662c480d1046e011c07580e101d21f4c8538b8b0b5a07646ca50a79a921ec46aecce3216237226a4cce5216237325c5d1bf1b8907660fa917f008e038407580d1046e1f3c3e983ab046a20cc0878589016646c486a83e10b5a376c67186a903b2474c6ad47d39b4a368466c85ad0fa520ce8bb8ccb2162344a3e7cd8519aa36042d690b11afd)))) (q (q (ReplayFast.packedGroup 6 0x13bc068917f068a46b43798d7d10661be4140886b10de23dc47488810fe613f405f832b05fd034602384ef01a23294497883308f64692419cce31b6235f426488331b65338e21184d1099635fc4198dbc994b0cac19a8d62925f011c068822900fe017c05f87f311d221bc14091a109de17b42a6822900fe43cc23d91511a1111ee3cd879d06861bcc37b86570bfa1c9a140c04709de17b42a6805f22da0762068c4ef0bda15342f4822900fe1e7c3a3873f0f360d1c19f86f30dee1c54388867300da43cc2ad860b020203740448d7f1ac20bfc68483350992454204ac0d1012a0a0423d8da50e3724bc03f822907561c6a497c0e101d6357238dcddb066641746da84d90116017c05f87ef0fe623dc47487e5104e1c6c4978d95194a35246e490b109ba449c6714d498f361e743c884f30e061c8c3708be4994b017c05f87f311d221bc3f888f9106210a416982c500260f746eb8d5b05be36b4135863100b60bdc14e492fa0ba376c6da84d90666017c05f87ef11ee1fcc474886f104e1c6c03587f111f220c44408047067a442c6e4892f222218fc15782610dc20b92497c33301160f6c009849505ca126436d84f88e37376c1998db500be45046b8447b812a0a046c2808b1a6235c423d808b0676373a140c0d1012a376c02387470e7e1e446e0828101be03a407080eb1b2a338c6e480851b4a13ec6c286a907562644497833d01ba137c6da871b0cda375c3208be08e370cf438d835b05920c5c6ad492f8f2203a46ca80eb1b92376c6b8892f194a1b743218be50e36375a652c7470e7e1e445f0844d0cdd24be6b88ddb0e8e1cfc3c88db50fa719dc288c64b17c113ee19d918a850302546e08da501a202546ed84d500fe017c1148339017e1fc447c880d106221e4140917f1b0a1aa41d58ca505ca003c0eb428181a202546ed84d500fe08a402f8339017e1fc447c88311ae20a046c286a9075609941724281812a35c40688ddb09aa01fc114805f067202fc140847b85723652140c0890fe223e43e487ef11ee1f9404a807f00be1e4419d918b05e20bd467182f704c200dc0ead035012211ec0e7c1cf0029025606881d5012a14446a4892f012a03440ea85111a9236a4199808b233a08ac03f805f017e1fbc3f988f711d21f94440886f21f2362c14084fb1b4246c43e9512785fa449a87cc0d1233a01fc115809503aa14446a48da90666017c05f87f311d221bc3f788f71102011c19e910b238e36826a4c22b00fe43e419e91d521f20cf46a450f9a2be0cc487c8d498f6235228dfc50d01b935268ce833100be02fc3f988e910de1fbc47b88810fca41746dd8d9909f6022c6a48dcd23630bf426e9127a3e240d287cc7b1008e442c8ce805f017e1fcc474886f0fde23dc440905d1b7613ec6e6451183aa03442889127125e03440ea8511224e022c06d849707b60c948ce822b00fe017c05f87f311d221bc0688da900be0a0487c8d64a24f022c06d849707b60c9482e919d045601fc02f9127017e457e07080eb0f623522893c7b10fe623a4437919d00be36ec2ec84268a23449c288892f81c203ac3e94511812a03448938da90666075482e919d045601fc02f80bf0fde1fcc47b88e9110246fc8d0882710de022c02384fb236213748af8493092e00941ed80dd125e144437086dd190146fe068919d00fe08ac04a91271b520ccc02f80bf0fe623a4413886f0fde23dc44081d520ba011c88591bf238f417427d8d9ca37f46c46d9510b8116442a8d8c33300be45046b6512781a2075404a822b00fe1ec4893515f89ba457a8aec3e901ee1312893d12701c203ac6a451278662467402f80bf0fde1fcc47b88e9110221bc8e6905d1b76022c8ce804709f63734885c4dd020a357e8ae849689f7017c04585d9084e13dc1ed84990929025604a84fb160745fc6bc44fb812a073427d833b0f9f35943e6c2b91b1513ee0e680d1012a36a40ea808b0f2246c417a826d09f60cdc8e344fb81161e4417a8031092a126424b84dd04da0bc417b873f20ba1d1c33b919d045601fc02f879b0f3a02fc3f788f70fca220481a8d5f231602943918589221613ec6b6864b1b65162636d86dd221a074458141cd857a358204ac1d5011603448ce822b00fe017c3ce87cd01b60c942498497093200c400e83db07d246fc8bf833d039a35ec6bb8589007a03a43e780bf011a1fbc18f88f70fca218c04a8401224e187c14e51bf8f9a46fc19d91d2a3ab03a40758cd7216236428e9c0d10f6247366ba91c3857236628dfc0d123991f360ea80d123621f348bf91cca363022c023879101be03a407080eb0f9e0bd401180dd09ba36448c58cde8f9b03448de81d5233a08ac03f805f017e1fbc47b87e50f621f3281ac0370129357e66982b519a11f36045807f008e1e446c482f105ea0bdc018826d092a357c24c90350076025467241d581a216b48fc8d9e81a3011c0ea80d1011641742748493092e36d424c83db236237243e691b9811613a424b8025214f429c37951b18f9a132c07586f30dee1be431f84f920664442068c1d50f9a034427181d50de61c543878d9505a6375a068c1d501a21f3619f8345237103460ea8dc901a21f346c291b1045236928dccd95057235c28d8c1d51b8244546d250fd8992017c87e51158dee18fc26480eb00fe017c19880bf0fe2) (ReplayFast.packedGroup 6 0x1b7432586470c8219245f28d730d3e0d545ee8b2b05921b1c3ec41d581a202542778da9039e0ccc263807f00be074c05f87f311d2209c8a08d64839f0344581809509de13843cd879d039e1c8c0688da909ce13ac26387470e7e19dc8d281d503a612dc3258d491ac512de3c8910d17c507560ea832d066e358a0e7c0d11606034404a84ef1b52139c27584e101b6033c3a3873f0cee073c3d684b70a22034466c44b78f3e1e7404684a1098212da3d6c7911afe4494178910d06aa2f8a25bc79117821b845df41cf81a2131c03f81d303a212dc13481cf0a2313ec6bc41cf81a202542778da909ce131c66a81cf19a512de068809509de36a427384c71afe35ac0e7c337039d09a601b84a101261f9c47c888309ed034604a80470e961cfc06880df01ce03a407080eb1a621444042826908f234e425b902d0f5a350225bc5d70e961cfc88f839488f313842758db284d3025406880e701c203ac288808501d234c452683ab01be011c037842308f217a469c82692162124c6a284b70be611b269cc06b067a037223cc09509ce11e2288ccdf205a333a134c4230e8e1cfc3c884b50cee09a48168d431a9a34e4354851084d336f46e686a904d134c669e902d1b21293642b902d1a7613ec667485799be13ec6c047d39b1213ec67244b58e8e1cfc698447981a203ac07080e9016a02cc114809509c211ec6de8d9119be13ec6c083ab015f02bc47c8857079902be406883110f202ba134c4230e8e1cfc3c887d31ad9034604a804701a20eac23c847720ba139c2f48269149a12d44c88d93195b1e6c3ce84f3099e42842c4c3451a8d12d6045809509ce125c82e80470bd200946b484b51066467a25ac08b09ce124c82e847703921e7c3a3873f0f22428433b84cf096a36cc046902d0a1e468c10b858915a129361348095008e11e427385e90f361e7426c84cb149a32b41a289912372351e6a386f2995b022c2738497004a011c2f484931066142486d4a4d8116025427380470bd2124c2848dcc9323022c24b83e9004a124c3ce833d2216037407b903888f308a404a804700be09a426385ed0a9a356423c8db121e6156c6888dbf021e064c0b487ff11ee2074846847f1b8a133c6de902d048e350a23fc345235911e604a80d104d2356402384c70bd217b41d5822900de1e4426a84c908f211fc5e08991149a441c2d78dcd21e6156c3ff902d11ee3534656881d048d29361a287cb068e35ba4c8c7911326264402384c70bd217b43a5873f149a20cc3d69106949b175c023879b0f22364c2ad83d704b640b45268d5b0326371a6c9c79b222e36ca6b7c79b0f3a1bcc37b850f1b66195c39348338e8e1cfc19f86f30dee33444194d598846134426591071b7a466c6ac4c9b868a46b437b8c9d1b1a19648e545af808e16bc2f6854d00be36ec64d855b021e05a40c98dd4993b0cf464e4d5d8df213f26add11f1a25355e15c8d558582353a64dcdbb21e6346a64cc22900fe45423d6d0f3072916be27584ef1b7509a60688331075601fc1149202815f0eac198822900fe1e442d785a9231a1aa424282e513260b8c24c86c9001e098c134826705ee1eb40eb81ed078a023c4708c991936014c0574d478dee19643934d31867e1bcc37b88338e2219ca23dc4e109de3732068c229012a01fc3c880d1011641742738497006211ec4198d311a0a0bd419d91a109b24732419c08b09ce011c2f4849308ee451426585091b0111ee02384e70bda1534045849707b600c482e805f0f2211ec6988d0505ea46f419d80bf0fe623a443791a100be109a23dc04709ce022c24b83db0926126423b805f228a338c435886f11ee23a444087f309ee02fc6c083252372469a068c095008e0344419847b09b2441c26a91af00da022469891310572363c19d8cd088f720cc19c8229012a01fc023805f017e1fbc3f988f711d22204437880308f645fc6bf8cdb1afa43cc2758d090bda043c2a6855b02d2064c6c14cdb87c2336c671c04700be338a66dd17f09c236042fed0fd0dba13f223dc833067208a404a847b039e336c04a8229067201fc02f80bf0fe623a440185fd008e017c6b490f309d6341c2f6810f0a9a156c0b481931add17f619c805f017e1fcc4748803008e17f406d85ed0a9a467c879855b0572017c6c98d0b032605b22fec089008e1e7c3cd879d0f220bc417a802304da0c8c8cf84eb0bda17a406e85fd0ab603d43054cdb867208a40eac23f00fe017c05f87f311d221bc02383e103aa358c66d80db19c717b42a6842699b702243c882f504da452a0eac3e100be02fc3f988e910de011c32590fd085e15342f684e1217d073e044807f00be02fc04a80470f220cec6a384fb05e20bd417b802304c2073c66881d51b6133463cf879b09d617b42f480dd0ab60414497c1010c1507563f888f90f921fbc47b87e500fe017c6aa8cdb007607520e7c07f00be02fc3f888f90f921fbc47b87e5125e00ec15a8d6b19a60f840e7492f8fe223e43e487ef11ee1f9403f805f1aae33441f08037039f073c048447b867201fc114805f017e1fcc474886f008e35fc6b0892f1afa43cc275847b1a1124be023805f07c2192c21790fd0a9a360427085ec906702540688d89011234c46ba8281238511ee2f6810f0a9a44b2140cd89011234c46ba82b523750346114807f00be)) (q (ReplayFast.packedGroup 6 0xeb635484fb17aa121c1f183e5075a0e9c3d5849d093e2382288c92d22fe044c8c4807f00be02fc3ef84f3012a1e6c3ce87910a221ec442d83ab17aa1aa436d86e117ae2f4c38e865d1b6a139c6d8485b9b0a13ac6be47df822624b48bf809500fe017c3c8885b04521f646a78d791b52139c6cf83e10d5213ec5ea887b039623a41348af10fbe33641078cf300720674039485b925a45fc0899189012a01fc02f80bf1a1a1fc447c887910b636946d484e71b3e0f8427d485b925a45fc089918900fe017c05f87f511a6216c68691c519b745fc6c284e705031fcc474886f0fde23dc440917f0502336c6bf4d0d8226033c496833d00d6025403f805f017e1fcc474886f194236a46868d490c7e0abc13582c91aa5352602f80bf0fe623a443787ef11ee1f6c035911105920f6c00283dd1aa601cc6cd826b00b60674019811519e534362eb84230e7e1d242b78d0d0aae30fc370842c994301fc90382df8f620a02089c92d22fe025403f805f0f2213bc27484ed1a9e35246ce8ca11afa36d46d883ab06622f5405f86a70d561ebc3f888f9101a20c443c81db03ba4634088c4830b8e003c0898111236a0b7a6a7c229045636926a4c07f00be352405f892d067a353c1988d590dde1c448784d59866219648784d4f925a45fc19e8d590dde1c446a742dd89e61e7c3cd82410c0e0b726acd17f0cb2353e16a8d869a9313a4496833d0fde034447b863f1102351e6ae86ee85bb1e445e88c5d05ba0f246bc40d18fe623a443787f111f2203487e911101a2367a6a0c08923a2274a69ec33f22c9209e26380470bd2441c6d9808b104d338e3d88dc91b0a04145814be59b921ec46e64be38c7e191437787111b952f8647c88789607022419d80dc905f022c2494357899a132487542f18f220224178835701b91f9e080825e89f712242418d79094213ec66c45118fe223e4418880d045201fc8508281231a1fc447c8879101a08a426380c9019e025403f90a10502120c1d58499093612840ed8daf19ca07b402a80a8891b358427d8cd284c313cc3cd879f0c0e02543c891df050107662888cd8839f073c3228d710aae341a0e7cdd70aae3462068c229012a01fc00883e103ba0eac0ec4095812a03440e780e701d619220e7c82f091a45fc13081cf01a236746c5905d08fe0b348ad87e6905f0d1c0e78261091a2c0c19e87cb008e02542f4899101a2456c5f0448d891a1b5c13080d11b3a20bc82e915a891b03442468da8960709840e780d116062f746d484cf17c6362c19687e697c72c0c19e80d1039e09845818bdd1b52133c5f0d0a50fcd2f7623f8d9c977f16142b64b0381a212346d484cf105f46f43f3c261012a011c0e785ed0a9a034403f805f1b3a43cc2ad8d0d1b46043c11381930dbf02fc86f8168891b02540e786df09191eb639386790cae07546a746df808e17b425a833f08761bda130c095008e073c2f6854d0bd2034403f805f04c21eb436f882f1b5213646c587e70c920cb410f81a5125f02fc3f787f311ee23a43ed886f00e60014213482f81a20d1437b86591b160b4c6d348278a12124a3fcc3db07c212dc6de47e79b4217c46d147cf8e8e1cfc37986f70d3219ca3d6c261012a011c0e785ed0a9a034403f805f09961b7c8bf83371b5235e46c583330e0613f4442888b11d2217c43787f9085a02fc0e98d48866f0d1419b46df84c2123606887ce84c3108c04a8047039e17a42f680d100fe017c1308991091a191c36f8da9220e2c0c19987d9017e1eb46cf47d9843e34fa3d6c3e10a9a017c3f988e923211b7e19e879f0f361bcc38a85fd8b0a182a246c261008e02540e785e9132203446cf80d100be073c04a80470bda15342f48261067a0cdc6d484cb09e601fc3cf879b0f220f84213886b10de23dc47488810fe613f427b847d0dbe02fc0e989931a721614497433789961bcc37b86f90c7e17f2130c423039e034404a807f008e017c25a8da909b2098419b848d10de23a43f980bf043e192669f8647a05a3682246c4d90846011c2f6854d00be12341ed83e1096e449421644b78116125a19bc32506660cdc6b08d6d0112041485a80dc891b1364671426181a2108c0e784b51b5209843258d6484c3017c0e78095008e17b42a680d1084612d46d48261091a136439f87470cee01fc25b84d9221a17f6216903309f9123626c84230fde1fcc47b88e9110221bc27b8427085a12641ed848d224909860688423039e12d46d484d90e7e1d1c33b8095008e17b42a6807f00be0f84213886b10de23dc47488810fe613f413084b783a602fc19b8d6484c31be436e84b6839f034404a84eb039e36720eac2b91ad1073e068809509c23684068809509de36a427384e1098e175c03f805f0f361e743c881cf066607543918d9f193e362c2d486a90e062f940e983a7017e1fbc3f988f711d2220443784f921fa127c32487b683ab034404a84e71b3e17f40ea80d1012a13bc6d481cf066613ac26380c901b6035403f805f0f221aa43238be10dba0abc130882f11ee220427e46478e8e1cfc31f866d21fa1a64436835b11f20bdc41882e28bfb025427380d11b3e131c03f80d1012a13bc6d481cf0666017c0e980bf0fe623a443787ef11ee22042fe41d5812a073c27381d503ea0254277873f09d61d1c33b80d11b52175c3c886a917c2) (q (ReplayFast.packedGroup 6 0x11c3c88d271af2021c0ed41cd867e011c16e84b50de601b417881cc85bb123419f8071019e13a427784ed05ba0bfc1408113066a121a246c0e101d6215a243c083098e0cfc038805f017e1fcc474886f03b234bc0e58be3054243ec68942ff80e2011c3c88d2b03b635f216ec071008e1e4469081db1ac10a0603880470f2234b46bf81dba1ee07aa0ecc07119d211f40684113845a08c468b82a11a650346041805f012a02fc31f87ef0dde23dc37c9148812b017c041910521f901c606880eb01d2039c37181db00fe025406880b503b21b8c2438da901d6011c16e833d00d60bfc14080e901c2044c8858d9f09f621ec474886f01ce192486b83e10d52369469f805f00e229ec21381b30aa2368a243c1d90756011c04a80d101d2038407586e30226037c16e8791130e34e404a8503090d0b760ec8047012a034407480e101d61b8c08982dd19b236a46b290b11b3e1aa424686e3008e025406880e901c203ac08982c1089a369a246cd651b521d1c39f86771b3a192c63542dd83b20b64023809501a203a407080eb0dc6044c073879107562f54246842320ba16243d886a905ba40b46a14589891a1b8c6ba8047012a034407480e101d61b8c08982c1089a3772246c791012a07641d586e30e8e1cfc33b8bd30dc602543c88bd50dc242720ecc0d101d203ac37180e703b2076e698858883b3034407080eb0dc6039c52681d917160344070848d01ce03ac52686e30fa6011c04a81db0f5e33ec0368ce28f5f1d1c39f84230c9619dc4e78ce283b7011c04a80d101d2038407586e302261d1c39f84df0cee33ec3258c6b0db614140ed41138e8e1cfc3c88d911b42373442b83ab0f622f546e486a90dc236f45e9905d09ce044c33b46e38dc6138c69e91568e37430c43646e381a203ac07080e901be025402387911b22368466f8857067e0eac042898501ba13bc06880950f3e1e6c3c880711492121c2ce86008d57363c2698d948d4f1e6c88b8dda8c8f0b4c6b945afa26a35d2068c0d122ad16266c58479a14636621d6c79b0f3a162216fcd950aae342a0edcc6f0dc231b2068c095008e0d1c496806b22fe0cf406884c70222076c86387cb233a0b7c6d484d50226041406e86e313a50b7e8ce8095008e1e4416e83ab104e261c66841db8222131c19e842309a2135c089910b1a7a441a089cdc91b7a26442f44111898e132c26784c906ae42842f4847f132236c2068c0d1022208a43ec86471a9d044608880d1125a0cf48bf806b068e025403f804700be044c3e590a5017e1fcc474880305fe0eb416f81da85ff36846d48105221616bc06e42df8f220bfa0edcd671b11044e23c811303b60a043d882dc8503368426f8d9c83b7044c6e684df1b75044e27184ed1b650446068892d067a45fc04a807f008e017c08881db231202fc3f888f910f2044c140807f125a45fc19e80d10222076c0358095008e1e4416f82ff8756261c3d880dd020a37320edc34700be1bcc37b8d3d05fe18fc6d087f906624402088c0d1125a45fc03f805f0222072c8c480bf03b636842708da483b71fc447c887901a2072c496917f012a01fc66d871b09c2139c23d84fb1b79072e27784e31b910446068892d067a45fc04a807f008e017c0889189017e1fc447c88791942044e6bc8da11b52442c27d8d9e822301fc3c884e909c636f46d08ca31b020f8419883ab017e2f543f886a70d561ebc47c880d106221e40ee811103b50346496833d00d6025403f80470f22044c06882290fb2040406e80850116261c66c8d9f039609a2130c5ed177e17a2068c113125a0cf4035809500fe011c02f80d1214a02fc3f787f311ee23a4440880304c2326c1d68da91b4a367482e8cd10b5f35046cf43ad867a45fc0358095008e1e4416e85ed0bd216bc4c883ad07562f544c386a919a236c21d6c54d00be35f42b3855b1a12360c087819302d10b763c88db51b0a376c82e83ab23ba3702130c07f00be044c496833d01a2429405f87f111f221e43f788f7110245fc04a879105ba098464f8d791b52367482e83ad1b3d0b760898c9d12590346089892d22fe025403f804700be034416e9189017e1fc447c8879050235e46d48da509f617a44c88d9e85031fcc474886f0fe223e443c880d125a45fc04a807f008e017c38d85ed0bd215344c8842705020044407471b812a01fc6ed8d850e3613ec6e042dd884624b419e917f0de61c4419b82dd1b490cde023805f0bda153419b42dd89e6025403787911b0a44541d587df1b810346089892d067a45fc035809500fe017c0689189017e1fc447c887904c235e46d484fb1b3e022c8f54261822624b419e917f00d602540e480470f22098408080dd130e1ec48c742618bae1ec413040d1822613cc496833d22fe01ac04a807f008e017c3cf879d0de61be406882dd1a7e040406e8085011633642608d9f0f5712844cd42dd8bae0b748c240d1925a0cf408986f70c7e1bcc37c917f00d6025403f804700be1e443d5810101ba022c4c380d1079202fa3d5c5d709e6025403f805f0f3e1e6c30387aa8fbf261c8f347ab89fa272c8f2451183ce091a27dc3e10911121e3c88bd087cb0d5405541138fbe044c1148d4f09d63672089c7df125a45fc0899189012a01fc02f8791017e1fc447c88790a22327c6bc8d9d1b5241742758d9f1b4a) (ReplayFast.packedGroup 6 0x1aa46cf8497098e1374273848d1b4a08bc8b741358222076c19d8d78822301cc023879f0f3a073c088917f067a07d432486e509e6022c249849722ba34e2088c1cf00e2011c3c881cb0222022c82e84971a5600bc0f54111839601cc8de81cf00e233a4023805f0f22044404382a1217207ac0fa81ed0212045c19d87af0bda153424087c70d5235ac6d88d1119ee09942ad8039030a36fc0b587ff100a23dc46987fb105204d415385330c8636ac2238dc28f8f0a846bf8d09045a16ba240c0470bda346c67f8d751b7608b401c81850ab612046ea87ff11ee1fec09a8533058242446d747af867601c408981cd0b5e1eae3d890ea8b5f1e44043804703d6045c08482a100e233a402f808309aa1aa46778d09030a059c40288d30fea02fc07380e11a76432c66a41cd80e2044c3c88087008e07ac08b81090542017c6c48ddb090202048ce880511a61fd43d580be822301c40238d2b1a6e1b9403680890676334408841cb80e646f40e78071008e017c3c881cb0bda15340e684770116125c018802f07b6425469b8d21204613642178873115220ac84c807100be450469141cd839e011c0e585ed0bd2108c039873f0e9216bc1508bbe839701cc0e78071008e07340458497005e42540e541cd80e6108c8de81cf00e233a40239107039a07d419d91ef010246ac3c88087008e07ac08482a100e2044c68d90ed225a1eae07380e107c907d63cf879103e91b9603891fa8dc70204896464980e233a40238d2f1a6e442c8a9447b81b6033c0388ce9008e1e44270847b09ce34bc6de81eb0d5200b417a8d808b5f01c46748d371a42450c8a94281898e01c4674805f0502020405f87f311d2200c24086a91a2244ec67b448180be1202140c4c701b6033c02f806f0502020c05f90df227912d66888cf7066f020401c818522dd073e3a5873f00e6073c150838e85ff1e4406d80cf008e07ac01682f5022e0424150807119d20cdc27382ff090f08b468d8d1106af1aa468442ffa34e03ac263807119d2017c1ab82ff010202fc3f988e9100616bc02f864b0903346c89d8cfe86af03ac26380db019e017c04a8dc51ad60a04688835719ed0cde211879101b6033c02381eb005a0bd48d3802f01d613cc263807100be044c278849509320cdc8e743e59a9a432c6724357810209940c286e4866f02043e342ff9b12192c6b041cf80e233a469b81cf22fe0bfa0e7c0711a6e33a469081cf05ff454c0ecc4e70221073e0389142839b01c40e5cd3702231ec4699407380e2011c3cf8791067e459c24681111a4e021c85c81eb0042045c0ec807122c6349c3c88087008e07ac08b8cf3030a455402f84c709d213bc2768d9f1b4a36741f080728223459c19f8071008e1e7c3c881cb066e072c088916700e2073c17f833f039a1bca17fc33f03961bcc02384b500da41c20e7c79f0f3a021c042808b199a13043d58d2c839b01ac0239070839704448b3848d00e2011c39f87910e92033c26384e909de13b408981cf039a34bc0e58dbd054207ac0418d130ade04242ab8bcd079244b20e7c07109de044c27684c7019e459c246833f008e017c3c882ff1a56020419882a103d602fc6878109022e1fcc67a88e9030a43a20e6c07109de044c27484c7019e459c246833f008e1e440e782811a5a370404083310399073e5ce81ce85e3155c8f641cf839e45fc03884ef0226131c06480cf22ce123419f8d230662034404a84990936128431f8d29199a1bbc02a83e4839f01c4277811309d2131c0679167091a0cfc0238791039e35ac1408d2d1b820cd404081cc839f01c42778113098e033c19f80470f220bc415081eb005a0bd40e78331066a35820e7c3e10106459c246833f00be025405f863f0fe61bbc474871110de073c21342f180e213bc08984c722ce123419f8d21066a025431f86450dde1c4469a4111a2ce123419f8071008e1e7c3c881111a4e021c85c81eb0042045c0ec807122c6349c3c88087008e07ac08b8cf3030a4554674805f098e13a427784ed1b3e36941788d9c8223459c246833f00e2011c3cf87910902044419bcd2f03eb021c85c81eb0042045c0ecc48701b904468b3848d090201c4023879f0f220764088847f1a56021c85c81eb1a72045c2434111867e459c24684810de61c440388111010e34841608d348223459c2468481096a417403681d9067e1bcc0888331010201c4023805f1066044c1ab80bf0fde23dc44081f50df2459c246807119d211f427c41d9867e459c24684810de61be40888331010201c402f8423099612d419b8113017e07643f788f71102460427c8d331b8212640438492891b01c402380e701c203ac6a28cdf219634ba240c07109de044c27684e9098e033c08883310102459c19f804700be1e4405f87f311d2200c24684811a5e072c15081eb1a26042408b85898aae47b467c448d80e2011c02f87911a560a840f58d0f0212045c89d8cf4890301c4023805f0f2207646968dc1054207ac6888109022e155c8f68cf6839b0a840f58d1102124722088d167067e01c4023879f0f2212340e6917f1b02348c0888087217207ac08b84811a72121e07b8101043512060388d23054234243c88087008e07ac08b8cef030a00e4674805f09d213bc27682811b0a0bfc178c48100e7155c039842705bb43043ed41db80e2))))) (q (q (q (ReplayFast.packedGroup 6 0x20c05b8d6522fe35e40e586a91b52034405d822f0442369469f84ef205a0eb205dc05f017602fa068c4c709a22f7205dc05f21b902de03987cd007301cc038804700be00e4045905d016e01ac8bf81cb01a2044405880bb0446044c27385ed0bd212dc24987cb0a9a0f6c24c82a11a4a34ac69b8d1d0bee109c697886b2062067a088d05d011611dc03880470f2204448508d2b03d600bc24b84e70f550446045804700be1e4409a811103d61f1c0178109022e125c24a84c709ba139c24c8479032e073405f808100fa34246c28cd5219626f20e6c05f0fde1fcc47b88e91102200c0cf8d130b1237220cfc70309f1065e02f8d891a360cdc67f411180e2011c02f8d251a02435469b80e909b202fc3f988e910de044425b83db084e15342ab85ed1a6504d6038804700be0a8469290d51a6e03a426c80bf0fde1fcc47b88e90fb621bc08884b7005e0f6c1f48d29007a44a2088c07103b234da068c06b09d20d1485383ac816f01cc01c905d08ee02dc0ea90ee816f01cc01c80b70116011c3c882cd03d600bc24b82ff09ba139c5f240b780e2011c27484b7005e42540fa403980e233a405b80d122fe1b941508487016e03448bf86e50f22021c02381eb022e01cc3e382a1234e04d402f879b0222344467b8d7f007206140408197017e131c656919d1b7a445c6e0419780be42a2088c0b701a245fc3728791010e011c0f5811700e61f1c15091a700be1e6c0418111017e134c26a84c91bb6445c6e6411180e233a48bf826100be1fbc47b87db032e1aa40888cee832f1fbc47b87db00be044467f40d1826a02dc0398071008e1e7c3cd879d0f220b3404382a1217207ac08b80d1045a088c0898d0b1a36343c6888d0309d617b42f4902d2196156c12887231a2613046658d150e0612840cf8a5881a301cc09a80d1222643ba068c0b7237a01cc09a82cd010e0a843e38791008e07ac0168109022e03440cb81cd09a6135426486a71b9907368ac82f701061e44043804703d6045c08490b903da1f1c150805f017e1fbc3f988f711d21f9440181cd0572434c0488cd3062a452a0e6c05f1a1644ec67841978f22021c02381eb022e042485c81ed054216bc24081cc826b02dc039807119d2073c8bf86e505421f1c24386e50f22021c02381eb022e0a848d38423220e017c11f8135096a35fa09ac791010e011c0f581090542469c211807119d2017c39f87490106098405f87f311d2200c09a85ed0bd215342b685f3032e05a209ad1a700be020c05f87ef11ee20743ed807119d20a841308791010e011c0f58117217207b4270847b026a09a43548ceb04860f9211fc6e50f22021c02381eb022e04241508423220e01c4674805f047e020c05f87f311d2200c13082810d5243b48f68cfe8503017c67782f11b0909861ab8d1a847f017c6bf8d1119ee370404081850aae1b7a0e7c423016e01cc03882cd0542073c08987cb05fe11ea0e7c073016e46f41668791010e011c0f58117021200b439f82a10f8e108c3a480d104c202dc8de8073059a021c15087c70f22011c0f5802d0212045c0688423220e017c11f80bf0fe623a440187af016e01cc8de82cd05421e44043804703d604243e38423220e0ae40e7423f8e921cfc211856f0e8e19dc0418dc51a22370489285571385073e6c78d0b05be020c89640d18f22036c17a8280816f01cc03880470f2203440e780b700d60eb41a2847f1a56021c85c81eb01ba045c11f40b7839e03440398071008e1e441668087054242e40f581ed0042045c24683430c8e02dc116822302261f2c6858ce71a12340c2f6855b0072432c68a8ccb033e0bf48ba464780e603440e782cd010e0a8402390b90f8e1e440f58021022e12341a18109194a017c32385ed0a9a19246b08d0719da35ac040818502d2201446987f50d5602fa324c0d1008e191c2f6854d0bd201cc166808705421f1c3c881eb0212329432486ed0572363c6858083225a14542648d908c93073c15c86488d5701cc3cd84c9222e436a324c0731aa9191e03980d1039e0b3404382a1008e1e440f58021005e19246b18d690d56195c323464980e603440e782cd010e0a8402387c70f2207ac0108109005e329415c86488d571bb439f879b0f3a1d24220856b08a2112c393464980e6363c6c68d0b0d56020c8968d570a9a1102246c0470f361e7437b86f301ba1eb411fc79f047d073e0688073008e1e7c3c8848d010e42e40f58021022e073c1d6834501ba08fe08180f90435073e0688423091a0a843e580730f8e073c1a18649047d1f2e03880470e7e1d2411682230226340c2f685e90be615b23e3c04701ce03a487a8cd68c930f842688083194a1e44043804703d6045c08482a100be02fc3f887f311f223a43e48803234a19243d7cd0719da44ac8f646498f22021c02381eb022e042402f8265002a00e415c8cf0891b034403980711a4a12341a286f70cb20b4c69a448d80e60b3603881f59a4a0ae469041cf88461f3a068c073173a03420e5d1b3059a35da09ac48d00be33bc6848111807247d2068c07109de044c271848d09da131c06480db019e017c6928d2d1a5e34ac195808301a2025424c849b094218fc6948ccd00aa02ac17b884480e701c4674804700be1e4403981111a4e458c6d4808703d64554017811719e6061409a80810666) (ReplayFast.packedGroup 6 0x46dc8b5809291570f3c3d448a980324312450c33f0e220d6a44bc469038109a60348268912b090c4109137236d075e1d5822903ad22461c0829e8fd71fac048488b8afe1494844487f87ba109a009c013085121f6255809290f73b4c2308eca90f3155c0b748778f460f62437c54d0c7e0a02435c64510cb0f74214486189be0a0242fc5150e4d2176285872690b71afc3c4485788261b44835862090a7087c3f5c7eb0f56090a428c10304bd0fb61f683eb0ea506de07d81b700964312426c04d2189212e0c586a6908b05fc1c9c77b07190e2e1c58745072520d68cc8834812b134404a4843829240ba244c083091113ee04184fa90830cd464c483d80ca4502419c4d321f520c603e91748d2f1f0434b482b80ae415a0c1c2210305034603680d0905308848e04827899644422f3c07d206900e601c85e68c531d5c31441d780fe075a170c08105c1077603f81dc88570194215442980ca10a2048c07d012112160418484884f0194213442f80ca10ba216c06508590a9e03182a682df01840b7416980c205a20b5c06102d505b6030816c82cf01840b344838106120a049c07d0125025e03e809686f71d6c1bd453b8eb214ea29cc7590a7114de3ac853685cb020417245358eb214d2171c08105c518ae3ab862a8c4b1d5c31246278eae189a023c069008d208e47888e4903723c445f481991e222ca3c4c8ff0f11205647f883c901f23fc40a480d91ee44ba372c8f70dc9202e47b8876900b2184428480390c2212a3ffc86110851fee430881a8ff322b445047f5915a22423f9c8ad10fd1fc645688188fdf237c46647df91be23023ecc8df11691f4e48588c68f9f242c45d47cd90be23523e5c85f11551f2642f88968f8f217c44543c791520f1a3e2c8a911891ebe46988948f5b234c42647ab91a6208a00ac8f900291e6647c88648f1f241c3cc478d920a1e623c4c8fd0f311e1e47d87988ebb240c3cc473792021e62399c8e70e650f1e42983c6802b1f2400a46e58f8a0052355c3ab04520cc41e646a7821e018486642ff843e0bfa324c0672191191e044906e8c7b0224834463b8eba1e3a055c085015518de3af863687071d8c1c144918116124224ac08b09290abe03582ae85eb022417a42ed81120bb2177c08905dd18e6044902085e7022417943b58f220ed231ac75d0f0d15163b085448153021405440a7810a029a056c085015905fe034817e8c431d7c31a45f78ebe18f22d7c75f0c7116263af863a8a971d842a545478ec2151a2a1c7610a8515263b0854887031d8c1c043858ec60e122adc75d0f1112d63ae878c876f1e441db43b38f220eca0f2c08703c9078e04381e283d3021c0f4449788ee02ba249c763209d123601c8cc4890f00e46604481807232fa23fc039197511ee01c8cb888f300e465b4441807232ca1f2c03919610eb601c8ca886ff00e46554379807232d21abc03919850cde17b837305310bfe03f810d03de075a178c8df10810b7e16f81f103de38e216fce6503ee3aba166c7c307a5079e0f3824280f3019c03c42a18092019c8a3428180da1102130c8a910b908fe3d283d283eb217c43e41eb809a417a023c04b008d01e60c0807883b7142c25d41d991ee202a0c1c10b0306059a057cb9d015d072e01784208223021c11d80b6817f045c01940afa2ae02bc696892d22fe47ec0e58d2b07c213441a28d271a460cc401c8cab21aa459c1308d2f1a6a02fc68e823f0596347a05fc065044603bc05f87ef0fe623dc474888110de10a431f8d46815f02bc496916122ae00e465a823f00d61e748bf81eb064201240ed40afa2ae24b48bf81112312458414080af03d601ac3a5873f047e1e740ec832083d7040419e806b0e961cfc1ad81eb0036005c157838f046a07d2057c3ab045200e43c88cb9198a135435480af17a90a068b0892d22fe01ac01c874b0e7e32c40ec892d22fe335401c8cb11afe45843cf87370e961e7411f8d5106fe07ac0259109009e33bc6bd84c303ee0de42528ab283eb1a6486c8d3882234584496806b00721d2c39f811119720a040ecc04903b10446496916103ea0444140804903d50a061308101067a45fc035874b0e7e1e7411f832106b607ac00d8017055e0e3c86c8269846a037211fc06b0e961cfc02681d882230eac11f83ab010a098401c8cc302021cdc39f879b0f2204443c48d3909de179c5ec82cb07320e746578b6b14922e540a2917284c30cf432c9194847f00e48b38cbb02021e7c3ce8791194e13042508983177a179c11b84ef1a7107d68b3892d067a45848bf806b00721e7c3ce8cb11b0207d400d804b009a0124884909b009e0abc6778d51098233546bd8659094207dc6c3862115ad07d601c917f196207ae03581db8e961cfc0ecd0c9071d0756135829c839f10ec2b641cd839a35140728cce839b03bc0718cde839713b423f419f834e091a0cbc3430ded04d63fa80be82271674305411181b2035c379916704920d5490240d1820a137c06e40b7820a01ce27080dc80e314543054047835a01e201cc071008e017c3c880730072349c6c59163010e0a840f587c7005a00bc0848117016e367c82e8497092a367406d84c709d21374273849903b60bd48c48da91b4a020411781cd017d02de038803922c6349c3c88087008e07ac08b8cf3030a042403987c719d2)) (q (ReplayFast.packedGroup 6 0x2f4439b4cb3996614d24e7c755139d163e3b9858f20f133a60fb8e6699cf0d0413982ae8ffb1ff40b34ce58202338c1358779067a0a741ad82990d961a4430a862106c222ac3a98381071e14f4108903c99c70cf466f427984f209ec3a94cdf84d60aba66dc5f30bd53366082851a99af192c2164cd381ee0c4c05547b58eda1ed2668c101199b08dc06e4cc3805e276c80581589983330470b82bd1f09213607d884c99830b4415b82cf1c1132de35f8816921324244754c6d886600ca5f2c6110c512f66250849b1c692f363858a4d8fae23ca16ec2dd084d064e71e81931c49040e08180f51c75024e250809293ef015c0ae49f38d5212124f7c10b021e389a36fc0610dbd279e02d803293b7186c4e8c7790ea5270e26c8641085126ce11090e502d9268e19e835a931b1abc4bcc2d9076524463fc8911113e1fbc36d86ad0e561eca4afc0f70155251e1ea82110f5124ae1b483b291a3174c052821a919f233c34686891761233e5dd868b175d18ee2d0863a906f096c1ea48178c1e189a3f8c6dd0e151ee632787cf115d1ca60a283808d3b172448145938b92150a256c7750d3a124e3dc855a82c3045c0f1415b82c200640ad41fd80fa01fc24989f717ca251c4e884ad11a21fec2c983c3077e25e44c687bd06c60e04094883703f9167e36d87b48b2712b44678593095a233c65b859f11a21fec03f807d17ca251c4e8820302521fe43f987ef13b62934660875d0eb226ca256c49313ee1ca425687bb13b51ca63ca895e895b1ca4256859f93a21fc403e8be5128e01fc10082410ff2164c4ed8a4d00e2182c4f985090d82268a2c9c9d10b2512b639487f90fe61fc44e88be5128e01fc041807d040209042cf89db149a182c2798509095a268a2cfc9d10e52164e3f8807d17ca251c03f820313b62f944a3849313ee164c2cf89b3025a24aa394c9d10e5226cc3ac881712be1e3240bc7291366124c4fb80830102205c4e18ccd092640dc4fb49c3892627dc35086a313ce1afc4f948178f2a27445f28947092627dc03f807d0ae2276c2cf85871256270c096851f0406205c29b49918f7a0f52394c49313ee1ca42c989da8e531ca44c885cf17b2268a4c8cc6d1986279a394c9d112be1e3404180810e522f324afcbe5128e0f141e183bf12be25e44c689ef06c6264482d829313cd27465f289470b822742667c11703c92f965f289da999b1ee44f986b113dd31b624989f718da10543508ccb8a8633163a6862099871ae44f74cc1810601f42a58c9b07f210444f389a30d8a12ba5f2c49313ee1ef45f24cbf8c4a32ee40c88ca99731b2c3934cb789261ef44fb4cb58e9e1622659c7f50f1932c63b99076995f0d8c1dc4cad911a22c4312872d0a691ac635b86b098db020c04086b50d9631b44f94cab8d3e1882654c41b0a9115be3bd856e994f0d844094ca58ef60e3a651c415194314942a34c9b882a152a64cc7c30c0101c63df80708927124c1cc908112f12f563ae87ef0d652f4e2928544920f1f4c41d449389262742480c5910a8516de20d85888927124c2e085bd17a9124e094807f00fa276c24987950b6e080c635894690271dec0bb838e8b6f204c42784930f2a01fc04089d1010622642db8731076226343c8890113661d844ed8a4d0d6a240a249c9d113b604a44838c9b1942257c5e9894707860efc4bc898d0ec61f0c3c887a90b96172452689a313662274290888f0a720fec4f3829309252f4e64d890713a2276c094807f0106173464c8979077626343c887c304aa1ea43b0875f1366279c480852117a622742b8888f0c1614e428483fb1345326e4e881290eaa01fc041807d1945241e4e889db02521d5403f808300fa241c4f98c9b12be3284651c7870f1a22643f8890104062f565ea89b299430f141e08947193225e264dc7a70f461d9c03f808301021b4c4f789e70db61ac434388cb119e232447787f911b216d42eb8c9a993327440948153028a26cc495857917a5241e4e8875500fe020c48386cf119e1fbc4af87f90eba0f141e089011931327e3e18c9d8ec61ea264dc7090f0613cc2b886009933251c4bc8153136531b64f786b18db61ac2635c7c317cb09541ea4be38fe21e325eec77b02ee160c2b54bd98d7627ba5ebc41520c52f564a38153028e25e41cd892a97a701fc04189010a4222745e8c88f0a6d2f3635989ee977f1f043d44bbd82a215225cec6190c2e00ca5c5c7d30f0d2dae39a87a8920316f448049078d6a241a578c5910c01293603f80830b7617245264ad786aa0f62526c9d1120226ca524c78706be213c1d849cfa2e21e0a4dec363076526460418081120926160a98384925b1e0c485c8ef1195241e04180810d96279c4f789058c221aca481c7c30f51240629085b691ff021407a80dc91fb006414c48fb8ba641b406e8085042d1cce32787df0e6523e602a80a880e708dc081807291ef01842ab883320a605ba3f2c03f00c2038c4788183219e1f92478c1fb012123a63b1875f053d239e19591e291cb173410d48e1807a10a416ec2dd236d237e02480a891ab1b5426148d38192031c37946098b3a180e30487a50c05233611681668ccb0a6c14e83650701197e32f86650ea5231e2e887a8918b104425d48c18b9612ea45fc15d0ba2085a45dc36120b522d61ad88b38f820f52456c0370956) (q (ReplayFast.packedGroup 6 0x1f0470b506f873a28da836c353064541ae136858891eb1fd447a8d26a0d30a542c4505f8a161a7c209846ea0af2c240988c38a09f1d543ac8b8ea07b185434a86368f6b1b743da50378466037281ac3551bcd2b261dd83c3159126ce03089b2925b1d9c340892ca0670eec1e18acea0632b041df8b7292171a04358890b1ad132ee65d8626a05f1adc647502391da1e0a810c131160d3aae0e0845f03792f563ab8bd49c2f0d541e94de184e60d0417a4bd58d722f52524c3bb14912f563088bd49a2f1d641e181311a2d323664b86bf19192dc6140846a957f2dc41df8abe976f23bc6934bad976e2eb435b8bae976f1afc35c8bb69ae317346b84d8989d212da3dcc67b0f71125e3b684969acf03ac6c448f7845e23da04ac0eb012907fe1df81fe802b018c00a41dd8456077266dc7611acd244635b891099af136466b487d81ca21f2478c23719b522b601f88f090bf1efc42f485d8d9a217241ec0e51159122626a848889f7134427d4833866620f2418c065106500de01b8830920317244804d9f80b6385a6acc23b1bc134de11d81e49a57174c6cf4ad78f822b5a392c2350e492f9635c8be49a431adc6ac49a381fa268a65bc67b196d060e03081829a0b01fc0418d2d20ba34ac0408d2322fe34846828d370e8e1cfc7554f3b8f2207a401790b71e6b0364798c4b7015d378e11d8de28e73194c39c4d258d92349231cc3410c713cbe41780db05de00c424a4ed381b612421dcc75107713abe273882e9d57192c33b81fc9d370a241864d6184aa3582748d0190619399e1b4838c9ccb1dbc3d94e638afe150a730c67f050a1b1c40b4e5b805a006414f492f925e000400682dc8c4b1afc3124e578ea20e42604c04d22f11bc627483430de10cbe132832e980f302472b86c10d7e301a72bcc0919161b146084c098d6e1aec35c8c089cab2d043618c349b7f0f0c1e28b1e99d336fc6748f349bcb17242a241a183423792724c7790c2a19b2607cc3307f6303a722c561211d079e0c6810f03e2038c0f348df81e6237a70bc3110c6237ce136829c83ff17040ff4deb8ea60fb46f4c61d0065243e3b3890f0f65379e3e087228c7b09cc31e4de3824a424a0f3c22103ce059a6f0c4e70bd11bbe045806907120e1c13a875307ea00ca376c6ed01b61bba3dcc60f196e1b743dc47398e821ce43a3874d04ea376e19e82ae9baf0cac07887072309375602a80a69b9f37ac0c88e909b9b15d42bb8c2a9b93240c12f49bb935a15cc4dd4dc78ba6086a6e2c2070151370e2de85210a6917c62f885e49b83088407686de8fd7038c3f54dbf83f607bc72d4dbd8e2e0d6a6dad123012100560408265002936ce3108db18e9a1522036c06d00d61ddc3394daf8c2a18823e5c5dd0f96202224bc6dd0c9911ee24b847a923b16f448e4dad90e243fc8289103001205a26d5c6110d72189a6d4c6150c6d36963a687410ad919d63e08d6a8ce319d43a086709b47368c79881f71cc5368e0fd81ef1cad32a629285cf195136863b387b29b3f1b5405284c49b3b36746f48ddf03e2379a6cecd9d1bc607dc6f94d9d83f607bc6f04d9b8d9618823eec03d236e10043cc87dc9b3301a4035838a9b2b165c83f4d498ee635226c9c51f0a6923861ee88e09b230ac415a8e149b1f0a9c859816e9b1b1dd46a44cb58da60a4c65a905a9b1718543394d898fc221c48f484269b0f0bd46c2c3690769360e0ae81570ba2150a6c0c65d19bd35fe1f484909afb088c85e41dd8b5a07726bdc227021e05ba6bcc22d0216061c0b34d7787ea1d4a392c1ab02fd0cbe19782a68e431c843d187249aeb08b40b74d73883e015c2c44d71842e239408b9092913f1fbc44f4d6f80d205fc01380dc9adb01ac157802901b935ae3c887a89ad31da43c14d678a4a35963bd875290c311c443084749ac718443124d618b9a181a6aec217042a01440554d418c2a35026adc77b0ad1356636c86130d59355e20484190065072e00c81ca9aab0f4c1a3870a9aa70eec46e4d518dc2193a6a7c68313f135363b88d498f7a156a6a3c08501121b4c14983209a870b6c4e94d418d2a1882483c6210bee183413f86af120e0c2269fc211115534f669e8e490936391269ec4a1094a3c2a69dc5d9139532c62c58cb09a6b166c83b4d138b96344a698c25b07b134be2e984c092db1b244b64d298b321512693c7670f05344e3668d129a4b1aec4b14d1f8b8e17044cd4d01810a02241aa8d009a1f02140438d0e9a3b17242be8bd29a373a9c0f88e2a9a2f1e3c3fd82029a2b0a0c14289769a27022c042850f09813446308862699ff022467f8d1103e207dc7554d1199fe02140448e2f03de3982686c0850112021c0e8808f1a1a395417c8e529a1f173412a821692db1af44d2491d8a4214da45fc8bf12da245c098891c92db04b4095896c917f244c49c812f127d224e4018892842702140138017010e22fc1094d0d810a02240438e4f1e720bf479d4d0b83a2275a684c6510ea5341e2798d038eba1f5c3844d018d9e0c7a46ec8dd0eb933fe0428089010e394c79781fb1d3533ee16d8b8b0d5d33e635b86c1134933de4a786bd12f933d667a89fb0d86258a67ac6b70d7a2592679c68b0c4d179e01b91b722d6179a678c24f07a933be04280870b9a094410b4ced810a021c127821299d70334060835a97a3) (ReplayFast.packedGroup 6 0x1d343a786190c2e15241da813f02a2054c043897300652df63648b7ca0cb021c04483b69ff339940198e7983c20ed2732c36f06e200ca731c087010a0862654d0cd098531be19d82ee97f31e1c44c901496af1b6c6d044a3882a128c2f18b4f8a4a17447314b378a4a398a4c6cb370d761af435b8b389217184c370898c902b205463786bd169d205635b86c316991e5e13683b28b53460435e86b716cd169e2d386bb0d7a2cea2d3cb650d92304a2d2c5d1028e16642a54581828e41aa251d1770b02105425184a7a2623182251d18d23222d2c62f86db07821d6c251875d0fde24ac16c863d0d5e399c309877918b5128e05f918d23222d2c62f86db0b4a2fe462f86db0ba2361449582d90c7a399c3a187790a8615243768c5b0ae2082c48584a7094639e22d2c3c11392272c2e886d120ce130c279808d014216942db862104fe19e438488d9102a0d2c18745a58ba21d3430c861721ae15222c0c41522ee0e648c680bf0ba216942d3879707822d5c5ac8b310b0211f486c45a7a3221d6c2e885a70db616a43ae87870fde403c44c8785180a16045f985d91cc91e1636d847d203e1ab416c872d076e072480a45a9a26245ba2d3cc03190a11f42df85810f0e312444c90d48b4b1d6c41185a507821ef45ac45a5a0ce1b442e884c30b5213cc411919122921b6c2d2820b19521e142d3876f189516962d2875d0fae1c2433c8f45a24e18822d4d15f0dd9169e368854919521d348b186210cf241922d2c5a51ff2169c7a245a58b4a16a47a851498ba232142c0869318921bb48488c7d0bb245248a3890d0f1216a47a8820b0f0b152c2a487851989464635b86bd16ad379e6c2892b040e379c19d83d0a2ef45dc8bc45818a4a16042a15177882a17441cd91771505463e36e86810e1146362e8875f0d9619d28c5c41522ad457e36890b090471d7c3688822a1b32d1c29185d91e5f24442d842eb84de0a6205fc92b1e5e106c36890330ba2361449581e11bce036c17584b7003a0fcc1fa80bf21b2457a8c4c3450de5435629190d4a22b24ac3bd9114a3071a6c6a65181992e1b0c5b24c118f2200cc1b78dea96c70a2482547cf8ef2447a24bcc8116aa31d4144868707362a0c495863d0716399c0bb8779188e31ec3078cb7115e1f6480787cf11e6426424b8551216d2cde59b8c110d922d8a8bcd1311905322e1f48494966f1b043618b3696b7322c36186bf16b545de49581470c7a15243a18e669917322c3638b62a2eb0f045555173867a1c7a8b7cc610b7e30128b6c8490e5e0dea8b5c3c1155d459e3bc861d0ea5459602880f7014d458e2ec8c4aa2c331842e08afa997f2de42df8b9a8cfb1844884867d197d457e2e7808b219600cc1f484c5041615228aecabb0b822e6a8adc7610d9a173c33a51598bb231128abc6cb0c2a1a4431051558eee1d4a8a9cafb0b8e30128a8d10918fd2ff65fe85c715e544ee3bc8deaa20b232c40d864ea06b2de42e38abaa04f1a8c2494de7a04e0bba39ac6cb105e125426e84e9206a4412259d1510d9a1f0470b84b309d212dc018802f2276035c1a183b3076e1cf441181e489671b343e08e170e6a137425984b70cea00c439e8de706a20f4a6f3c2ef07651cd636687c11c2e379c1a8836912563614177863d005a00c425b80d903ca208c39a838ca2a320bc24a80db09ba13a4018913b0d9e40d28a5cc1f0b822b828a4d1092156451a621c51f18852bbe2e28aee8137174c04d506b849e086a813c61920d52bbe2de8aee90471e44813435d8a421d64309876d2212232c1ae8822a28f1b843b687b2a28b14846594cad87f632b21aec35d0765450e2de8b9aa28316f42e18bf8a27b03d4053513b85de24aa89ac5150c1144c61b4892b0eea18f41c6512f811e2b0a58bc6b90d7a2c5a895d1830e4d44a68c98726a24f1d3c1da51258ef20e42659c7591965447e88a892aa22f41c41ec51158c7a399a889c7c10e39444612d86049aef0fcc6bb510d8d223922885c57318894416018801d2209442630986e10d59441e35e86bb16191fce28a871c895f023c3c687f3095d44161fa83e921f70a642c450f98d3e18da56acad515c2171c5f44ad58b86171456a50f780a602a287acae90b8e2fc2398c37b0e6214e2879c0f9015143c630a86910c6d43be26e84e90e4543b66ab8620a1d71ddc33650e98f220da44ed50e588d6013c2394c3b8a42147c61d4aeb8ae62baa86fc573188d437630886b91d1741243134e8187e6049482684b69cef3a0473b87071d1512c62e784b109ba150c29384b6a1b71ddc33b50d988c6188286bc13f006524b64968d20a1ab17642d850d387362a0a866c4b709ba131205fc08b0a8615141f480bea197173c20e8bbca1931d543ab8bb098c71b8463150c7803a0a7a819c0252065430e2958032920b1ae4482503381aa12da55fd033157d42fe159864e916f1fd445b427b84f609b431b50bd8ef20e3285cc52d006542de3408d68a16b1d343a08568a163104c6a050a9871e429e11c811d03c94296343870aa14713a437950a183920ed26d7c7f50a711a4e3498daea13b2364384509b8d26353284cc76d0dba1eca382c70518693b662d0907e8e0b1b7461746fd8e0a1bf476c50918db61b8463e508f8db61b84618508d8a5a1d4a2b7c52d02f615ba83cc0f122ed41de3df86069c2f)))) (q (q (ReplayFast.packedGroup 6 0xbee3948399040b0bec2da8205174d16d617d85d10ec232ec73c90fb22621e4435c836312e62c545cd88c50ae216d42928bd30a8605441fc8bb7174a222c33e847d16f116d65cd85d11722128c86c85d9028e093c1fc8215082207245bc8cbf050a16d2462c363118922ce8b3803285f70bec1b18ba685f732ec1b18b87162a23142bc8a37049e450c17d88b31751231658a88c519752d962ec8b649a9b102c2a44cbba2622eac1028728976f1ddc6f549e38252278a17dc6db05f52d96476889b13bb42842d948c58ece1ae414289dc8967142c36684b31189278e1fc854a9393208c8b746758d6a19d4496490b8d7227222dacbe508fa22bc44c85b48f9f15fc5e94729804644c463c836922622d641b18bab0782320c4f187290eae46043c387d312161f3c63f4b5d887611aa5adc77b210d2d0629589da93c71b1c35c8b648e5344c4615436386c639e4394892b0c7a447c3bd81de860342ac35742fb8d0e1b1c3ab82fb0f121e1c86e88d90fa61c2c17c88b685f70bec46c88b11192344418088b693bb1a2c4e449d98d8e1ae45a049c98f06407468849bb8af215cc53740a18142371a4d6c08b1abd267636d86890f66448468843058cf2353217dc6110e160bec1828cbb116d24b65ad86b70d7a1ae45ae44b58b4212d245bc6110d5d227e8248d62913b1ffc45c4823882216923c2c4e70bc918ae2748d77096d140628091be894f227c3564371806214ba104c72703d611ba069c75721b902fe1fd8dc3116e18aa036c56b0ada13ac2f440258a5640a2011c4a70efa082401185d308261b4481980230da242c420984a70efa08241b180bf0e52009462e8b4b183e317c40a8c5b14f2424403686810af22eda012c3630e52278c1b18729017e464401280d306bb0e7453040d386c61ca436885d301a6288c5a98579125a405423b909681a70d8c36885d3235e11dc6f384c280db236c411402586c630a463e8a850b7a14842bc91ac8047129c3be820906c6468487d80bf16fa46643c2869f06e20ed40118025135a26744e489dd0392034c290847d04f60d7444e89d922a2185403689ba8f0b129c3be820906c61e14394839d14f11e16253877d04120d8c3c2872913c70e745414785a332129c3be820906c602fc3c28b3f17d230a423e91ae8f0b129c8cc80bf16fa1df410483630a421ca44f1878522a215e4528847d235e288a3c2c6db113a232c46d878521aa1a3438549e3873a2a12411c68d23691cee46d870a8d6314ac21983f6894f45e425386b10da242c439d820916b2278c63f83630d7a46ac37086790d3e32141a5870b234a236239dc7bd10451ac605f8b7d233244c41048c0522ee278c8be89e513c60d8c8d0919508fa2d643af8791190a1b6c3588f2f22c60d2c38586830e7631fa8bec69f06e140ce285869f097640cc1b8c36321f646848ca86cb06e232ac31b81e122f946d61a5870aa36714ac3a951b189ba20ba8d7c6db06961a34358870a8e771ddc39d8752a35b4544465890aa3570d8c36883b503c2468487d91950c4218dc2069028a2a3223c8a851a788ee0fe425d5151a2a214da8d2c8c91215468e44c85b2a343053c8cdc297070545460948380a28b467c02a8218a28310642d750d586962cc285bc5c3180525e620984ba8d63236446489790d6140963c4890d0f650ee6273849084130ee41048b9aa02b463c52690b69e8b23cc3ef864e99531854875420999520ee41044cab8d9632aa104c0bf170e14845d38b7908fa08245d48ba71b0a24ac0e482d921aa227c35842098ebe1b2c34f87c1041219d21b8c69f0d960ed47a2836f06e2355a104cd85041224aa1dccca9073231841dc85a787822d621dcd141228a320c2b885210eb602fc5be85a70f0e1f4c3c687f9180a405423e9025039245442eb83b922c545168a080bf16fa1d6c2d3878d228a0fe43c387d30ff2320c602847d0f0a45448ab8c84a28302fc61546e584da31ba200c6e510c61002893c6150b5d43ae21d90ea8773449c34a843b0eee19cc2b4863d077143c636590f0a20f1b2c2fb4b7da282466a58dd10716fa2c6a80acc0522ee318480a8c82a33f085410c80f5015509ee2909014841309ec1048c6f07ad46762b18752a3372fa42df8c1e93a31d7c30a89d0a333466435d86bd1661466660086c916a9465630c86171ff1395672a86b70d7a2d0a8c9d05d0ad146361a58308a30316f4630517798c214846154ca9882632a28a4ce650765034e0698ff88a27144c26050fb810e0ed2654c6d121f6174c6f38ca8a1f700c400e861721f5077e6c281df122102fe20a80bea1b317442b8854b028e128c5d550678c261b64357420582a60e0205fc5d1166e419c05f815102a643643a7836f053216243d183d307aa0404102835b06760eda86cc0bf028e04fc1da83b303be18f4488c17f0715034e06982ee894728dc2bb8b90817f17442a48751076a07241c084a320ce17442a4851d017e2e6c5c88b79174e2ea486a847d0bb2244286acb9b16f240545d350cd84823a061a383d08f2f0cec07b835a817f17443688797017e18843a786171d0102fe2e88797219a150c3688463017e12ea866c6d10ba21d442938e81876a082c65447978da217442a585490e9a1d4429385b70c420ed46548463014212ec3cb8e80a0d71b6c487506789461744365869f0c42) (q (ReplayFast.packedGroup 6 0x23d429b472b8eae273c3958e8a8f6b054c84047718ed21b843d94733944615e459f46e794422d22327c76313b5193636d87711b55177636e8817116216ae46c8d548b3f126c384454f8b9e1312269d00b0a85127e12583d089070a8c1c643e38f6a448465b43a9849e0f421a4c3bf0f11099e30986db0ece1d543ea849f0b3e2d5c11883490e16236446d88c910363484357864d0662154413382db079a0ea442c4267866208c413388e30b56154426985dd114a0ea687f91c286931d9c36d86130faa167c5ab8231093e1d541a58349056e193c45e881b1192236c69086af231e134c13387330a9e0f8c2d585dd1146229c1308be1079a120c1d1849d0f11099e1d48267106a447224fc6130db61d9c4ee8783056e3d12244c6110fb21fbc8dc862685c3411c8c941f580b60c1a003c70301e21aa419984c900fe001c8c381f50f9a446c24284890dce0b8c24e849f0b5a1db41d583a70f6d001e41c84db000e0b828e3c4d710fd4716265855510fd470e26883e1084d470608e8d3690f308bc43c43ff87ba14cc1ff51bf882a1b4c6a051bd8fc246da17dc5d105f522560738894a377105465551b9916e09fc16c831ca3671b3c3e083550e3d452e1a383d29b631b4c6d88588a22b10546a04d87868609e46c350e38cd237a23dcd081053d1dce3b687b88b0f1dcc2c34c45814a31125f8c6b917e122de35c88b683b7173c0ed4d618f863582577caef2295358e35c8d628b6f1b442db48ad81c622b2864c6d322293cd63ad90c88e4b04543924dbb8f223cd26d6cdbb20ba02ba661c0311985241e35e89069acf018487148e78f8620da414c22311cd12fe0308dac897b12fc3d384bc85bb062c6b390511052004400182dca35f013483e51ad8eae1e228d5c353069e03722c3c5870c6931063408c4099a30cfc66851118b2a4442894d1290e39304e8d58c970d82304a8d5c6b70d763052484c9091a4d46961918321069e0bd2836c39d073228c204cc09920d9436e27890db0bc5468e06b80d90de54686042808b098546560bd83909c0737ac701519182e20e428bec7430e8a049a8bcc0f3015545de30b840f0c4145be2de85c31335458e3a78741071d2fe63b38bf8a2a3088c3f551478cce1d4a898c7790ce5445e2949092a22b18641468636a1bb08cc84950d980b2057286ac36d2125434e8b18c60a16318646f750a18a560fda7c9c77b236539e614b8e789edb0a641358b5a9ce7086c10b813d1ce5276e1b089da86130b6c1844e73810e00ca736cc2b0b8630126f7c6cb21f10c1e04590a085f30be47c98e7506063dba17ccdef05f20c1c7394def9cda0bf47b642ed86760bb26e7c23902fd21f6021887c85e709b417941879b9e06740c38deea1570b6c80d48fd805a23f2850c3e90065125624a861707d21622592c3c107762c920b4c10b02d142763b389cea12f1aa41704f35806200b479a9092a11b1d441c0508784d60e32621c74d0b1100963af8c430ebe380c0124497818a125a827c75b209d2fe63b78bf89acb14bc08d838098870d846b24845908a0e2a02ac0551885308602a8c43184139e681483651cf141263bc8deb0ea540ce0908752a02b37ac1c64f2f96ea0b6c5dc4e79827a0e02701c77b21190d9e09e803286cb0d941b380329bd70dac6f541bf82e206fa6f5c36d006537a61a282ae84173e847e683ab1e95081e103820b038d379e0b8838a9b8f1dec296836d0ea5357e2e8900b006604fc2a24d2f814a34ba69ac177071534a66ad877b1a231d441c64a498eb6292260fcc170bb2307a669ca790bb229ba497c065125d330666082d505a20afc7014c758eea31d265dc11902361d4a63ac36d071931162e988d498831b044e74c1d8cf2243a5b1c5cd12052cf61e08b6294d315dc53448cb804e232a510cb3d0ae615e45104b3d967a15dc50f4b49968a2d242ba8a2a97f706dc2364bf98eda31525f8c6110d5926b627489ac979b148428f8c40976f1de433749dd8db62f3469349738b3a01c2465c01702ba398a3b8c8b1213917f63e182550b9a17f2343d1a30f0d19d63b887bb0b361a6c31a4497819217b21b1c7bb1a69077e0ef85bd0b7e2fc20efcc210b862fea089c5090225015629085231839008e1b4849700aa008c8988c7906c62e8c0ef907b073629fa0efc4971cf224ac31e81de892f015401184970b6b308c2de8c58896729fc2bb8c44892f0da402a8023092e4454622449780aa008c62c913118f231d45a886bd0eaa17642da83c106c62e8a0efce670e86174417d81de80ab0da402a42fb828e34a2102c7c1222d0156898820505f60154641849720f6434a24bc20500aa0bec3ab8c4716aa0f0462e91311906008c3b085d10cea125c2ec915b0b6a0c062df8c0080ab445430882fb00461d842e8867512560b6431e8e670eca1de402a8b4716962d4c2ec86e106021eca02ac02305f61d842e8867512e60814495863d1cf2399c3bc874305b212cc0ef8147049e152410d83d100aa334a259c2890c22456c84886af11962064688839b0d0e12ca4b9d11522620bec6308c4b0a4608145ac83c10512008c3b085d10cea1d5c4958d850c7a07244628e6722c630143bc915b18fe321433d88172242451a462c5bf17f112ce2e884b310462a12394c7770ea619f630d8de883b71b3420881da8b6b148c3c687f913b9) (ReplayFast.packedGroup 6 0x272a6d1c39900a9353e1dd83c112a1268602a868b1341350e4b885bf12d5346e00b8029053d342e1088d0b00aa1a2c4bb839b1251342e3df8211019e00ac00b80290cf21d7c3658d011e620a642fd8da9225132e64b68d250fdd26ae8b789ab0b7e2662108c8bb005227ac00b829d210208440458caf0f821b2c0578c9c8423032c0608027002e084412f85c902b132be02a868d073a24ca4f5c0551a02351c2d8c3050d1a27aa182c68b00ab015418289e4894f11f435d84a70b610e7e0458085082612f2182c39f019e00ac33c83051a920a02474c08501121e8c19046758662359a2c3c30305fa3af202ac39f019e00ac33c80550b0e19d4140405580aa23a44b38d13135202244fe8085010e343c4a6808f20ca265c16d8d0b1ca527e60988e3891d3340402ac9f9195e259c4fe8d0f129a02244958997077e1f0c4ff85b3073e108c06780cd010a005c01486f30db636b465c832111d21ea42e485cb137226a44eb843b0eb201540e888c4997327fc369868913d932be044892b132e27f4687894d13fe033c0668089010e0b6c36d86f31a163cfa4fcc0cf13f219e4657867f0f7e14544f686cb225116ce35b89fc892702140448493063d14fe68d8e968a73397479581f71d4d124e0428017011200a4369829f06350e7e16a839e876f148c2d9439f819e033404480290cf20edc1cf8493055e14e483284ad13fa27e44cb8ea91972351c4b382db0dee14fa65cc0170052340414c4539873e14e2483c6d108264682461cd43130d223e16d898708fa260a29fc53f0c8619047be453f9f3219147c04493873e19e429c853f0eea124a29fc347073e14fc29c471383ee397a29fc39f13f20edc4fe86cb0052033415780cf0112021c33c8d850f8234044cb8967077a0b6c6a791290dc2116c48345398cf23634657439f876e19e47248df9076e19e472488c3068e0e7c3af8017011200a404386cb22ae43c438983f904fe340414c8d8d1b0a0d844fe8967132e0e0435e82db061204a41f2883f0f52274444785bb0a7e147429c89b891870e7c6fc90f11a02005c0448029053212b441889fd132e259c16d82d11c191eb63e08cb8873f030400b90c5030218fc30f80291bf21be4878868f11861eb4680829906e60e7a6a7ce0f0c8a3802686c2990e9e18da657cd4f13fd12d66d18e98876f32bc33c83b70eea030400b84b521890ede65789ed0cf21a244ff89fd010e02241db89970182005c86289ed010a00a4680829d12ce22ec3638d15077a26041af8d0d068e0b6c1848f391cd620fc424837b025207dc676894c9a1b34044b387c1010e02241db899710ba0ea44d4894d1a1a275a657ccaf0cf2382c6c689f89c1719e433f8d8d13d937ee70086a91c1537e606780cd0de509160f88244995f0c146574df5a1fe10a2657ccaf130227b43bc8361071a1a244ff8017117634040ea4caf93da005c0448029010e0dcc1db8997053e0a1c6fd8df5075637e2418c089010e32ba38dc8310e3607724cac96513f60b6c4ca51ed8da218820b9c13b02e6160c0e14c5d89d21242180c30118b941a6369841f20d147ae19080f7015147a630c828d0b6d47763d3871ca14b1d7c3b191dc913b1afc85246298d8e0c3c44e8628a3cf07ac1ec51e5872e29aa80ed1e5171d32de80e8cb699c300dc67051e587f62e028f1c4370ad94786085816aa3bf2e8c1428b1496a30a1c1418b50a3bb0c5c14d51db84aa181225cc4b911f1476602481c6913f1ae444f51d789de19b28eac57915012ba6574812f1585474e2bc8a84a3a3146439351cf8dd61c7a1ffc04507fd0ec61af82db0761167e36c859f1a4112261a38488918f1d8446351cd850a36aa8e5c3f3096d472665d803286130ef418451b98da60a4c6d451938da618da8c7c5cf0836150a701ce03006533462778cd0a27737ac89d4f27844e08ac7934fb18996133c7d851798f4e085a890c5250ef605dc2b644d38ba2134a024c04922f13e1679883e9015d2f762928bdc9ee334742e4857d1ecf01642a14f3d8da217da728c5d10a91230628788c098ab07ec0f78e50986731545498575186534463a18d109d67020403f8f3c9d5b0d0c17a4ea99d520b4416582bf1ecd3aa675482b305863e12754cf71056e3daa751c5cf0a953a6674c8e36990f321c7164e9d9c7a3a8c0f88eb29d333ab40f88e9c990f3a640f88ea88d07321c3414c8983f607dc79b4c878d0a1a2c3468c8685d701341754683a242323c3418c88a24319fc3448c94a23b00ec8db505984f20bd2815c659055d3d1679d837e9bcb1f0c1ea4dcf8b2237925a4c39b15792ce6040807f1ca52cd6110851102cd2cce026829f05321b4c3104a21847a40aa4edc0ef0489254e08e8dce91c7012c82c48bd89ca0fbc14048a785360754452c36100ae0e02451c73919c616221dcc3e907712166367831c907305dc0e2483587362c323f7c7ef1676156c1cc8b0c8f77132427c45878f76161a3f7c6791b191f561b2803302720e02349c5c90a2a1efc578455b8cf21a4c59d877509262ce445d855b0d062cd2349c6850d161a3459a8b33167243c42adc7790cf2254c4aa855b1672124c59d868b1666455c1478d57210204e43ea455b8ef20d8433c895312aa1a343448b3b16660a3c2ad87a30f361a4c4e890810236355a3eac39d14391f3628f85730f6f))) (q (ReplayFast.packedGroup 6 0x20433a45e780b61082070c0e10bcd1c0624d86810d5212164418be109091abe02c815e8d03126c3dd45219a360c8227cc171038512be3f684f8860b339c671832085bf1b7c25f8011084d079e0f38f6b05aa37da0f3c2c9059638220edcf471e3a3d740f38e7e80ab17142e38bea803f1a040ed82df0d960c1400f80550eaa19e468086af120e4204841814d111e12bc4b18961126e25444ab87ef03a2148435d88c4895f076c680867905be1b2c357801f120e420c840814d127e223c340830500aa1d544a086bd1236263c380893b22ae260c1fc847d095d25060ed8d0105be007c48390832102053449f888f02521a0418280550eaa26d44f8839f0a42455c65c878d07f236ba48dc05503b6340400f8907210642040a6893f111e22ec13f87550d7a0b44855490783b6340416f868100aa005c014829921e20e644bd46af802e00a44188d0d21f51a0634280548b6314948aa455b8886188216fc0550d160b7a21ec15308790b7e16f8da312ed076e2ad8305003e16c448d8681093238044fd847d0d5e076c4a58d0f13c11abe4b289b701160214013801710621abc4bf815f1296023c4fc48c39a9e25a41de894e8d5f33bc01146818d0226948af89488d031a044d3915f11851a0648d8cf50b62015433c868112b2241c4a086af0e0243ec3a7895c8e03457c4c746af8cf201544ad827f0eaa0ef416d87870eba1f4c17883090e021abc306895d882647b24adc4131e79241e2dd89071355256602a868112c21fbe8af87ee929301544fd868113e1250602a868d134d246e36985b1060a007c33c88c31236350406780cd088a250248dc0cf019a246c4a0c6f31c91246e3af8d470da60214044831f1a82033c065808b0056009c00b8087089210ec29789410bda00e448d838713a125063bc8615019e0334379866e9237070c0e28d3f02bd230e02a868d0d0a27d22d8c01f019e030401486790332230c48d86d3198a166420a851b16e216c43a78812923738040cc8305003e10542d2894b010e36140ed48c3896a007a21ec5d11cc50c1600f843d060a12d60a69080860b12d468084b50f820f4c21e801f2106223c25a893f117609fc1828cb9068e274c48d88c312b1246e4188986918701543aa90aa911f20c44cc893b077a24da16fc017005227ac16f4305860a12d23ecc9af0ae626fa2d8c5af166611d22adc5b100a90c16182839f139912d602a868d13a910f66d1897084270a6487842118a3e15cc29b401f803e32ba0edc965132a230c4d341998da2342a00fc199002e08440428029003e00ac1098e730b9a277c10981db096a0bdc21e44b583b634042ad41db8332005c10880850052007c01582131ce6173441889890332005c10880850052007c01582131ce6351c2e6895b0332005c10880850052007c01582131ce6174c2e68055096a076c4cf44b5873a24820edc2db077a066400b8211010a00a400f802b042639cc2e98d471972368c0ed80550eaa2e2c108808b011211f40428199002e00a400f802b042639cc2e98d4719721e9404391790cf2407c35986d70c1a1c7c87c81eb05aa3842109c2110426066221ec01700520b7e14e88ba833308446d181db096a066416f88311a02156c21e89411276251449e894905b60ef423e8bd4887b20c42ad89a1060a27344c5843d13d1156e02a868b12b910f616d88c285bf12d46d18211004e005c16f4199896a368c1088027002e066416fc1570fb106660cc86cb096a351c44782df12861b2c33c8cc485bf20c40458087087a156c4b1895108fa074469682df12b510f6418808b010a246c4be808f087a264c23e8cdd05be262221ec08703a20b6c21e82df13bd25f64c182db1349246e4188089010e230c4c181d11a460b7c4cf48c3811602140448087011e39c4729847d03a2264a447c831010a02244a0899b12b2023c4618cd513960b7e3df85c91939066625a8da30422009c00b81590fb220c46a38199128225644618cfe833308446d184b5002e009c0ac87d91062022c04482df122624ec49e8949126e11f416d8ec303323d5216fc831042202140438cff05be246c44789b5134a264c4b1812d011e0744713488f9062223c23e855a8fb325c449c896b12fa11f416f44b59b4612d41828977073f142c1cf44b58d9a01540458085004e005c28584c1097a173c1fc8159082612d46fc8e0f00aa383435c82111b46076c3aa89990eba1f645f2827f070912d6285808b010a12f400b80270d9a13042e781591a26126410886f900aa1df4043894312620b7c22285a3096a153426891c321fe221449389af09ea04b472e499990620f141df89eb12a124c66748e9c83b7007c042802b002e00a42dd8931133239cc0ed49999a86344c4ba41db8116250449f85bf03b624f249fc93f0b8a171c4cc8d13135d24fe49f85c3127a344c4a149318b82347c68989ca9237248448d847d12610b7e0458085010e0b7c7058f3303f6396272fc59100e1397604280871d623a840f88e3a9c1f244c2bc893e9c1b26d42bc89309c17022c042808705be3a7a662c415198a24026fcc9290af226c25b8c415019e03040158d0b0a3635045b84d0b8b9e106c8d04b37882a2cda499c5c90b22326a108c2111a1637e402a8e01073624ca700c68d00a937e602a868d12fd342e1088d0b1b4625d26d6c99f0b7e) (q (ReplayFast.packedGroup 6 0x34fe07787ed0f761f1c4044cff99fe390239cce41003e268467f833d055e0e24082806b089e43140ba817113d600cc271861b0cd915864bf84611c6a0e241c38cc9198e1ce43a980791c5238cc4bd80ef1a7e01e471480ef07120e1c6648cc70e721d4c0908e3301fa0cf467382af1c5e006c22a8561218a38dc0c0817500ca278269fc63f0cba196471b8e4300ca132c1ee8339085221c487f919722060f3403f87b10742389c6f18e3e9a5b338c694c2c91c55348e080826899cb01ac1c3875307da0484805852e8af71154720442387c210a203cc4231c6e21fc2bd8e411992331c16582d11c5638c4026826b19c6339403c87b9063238ec22d8d408847108c43f857b1c82007c03382cb05a238ac718804d19c619ac68fc38f086a37aa211c57b1c8206c442684229a1b1ec47214d0b8f6238ca43fce2d12ae15ee07d84551c6e15ec721887f1c6222842348d0b00ce0e2c11a81b10c92005c00c8cd11a5205fa685c7110cb20c1483f86d30d4934262308e3499ff01342114cef85a238c2674c555032a05b266ec4531c7933562f68e3e997308b4030800b220644b489f800f054d002e004800b1b1d32be381907897d7047c8194bd581fa377c0828e3b018e0af47168bd50ac20aba5eac1011c5203f46ef818b0442017c06f911d226e270c71945619992331c26484cb099a38e471b8e3f0ac222f25c5c4cd23092dc671d80ff089a377c512c2d31c81287e1688e4093f3022c00f8e391c82119c71d89f588aa109471b49f18c7e191437a87111c8127ae03380fd01b9239647291c0912b01fc05c80011c4e0f3444a80c3874207b40f1403581be030c88e91b7057a38ac01a8e2d04d60c1a037c06f020206f44da81c70302041471d80df13d6111471b90fd05aa21d472087e3223a46dc15e8e2b006a38b4318898e93d7041471d80df1c6a2f648d487e313d31f1c27b49e784460cac406462b870e0e246648cc70c5527861118081066204d46be919703da1aac1e68e270742078a4e1c0810662440a4dbc2cf1c6126d60ba8069098e26bc6ef89c3136e278471b84d109b226d471c8e431c5a022c1a280dc93c301a40bb89af1386071c4b28e3b1bbe11344eac2d51c81259626584c9099a133c71b8e391c7e390c04588bd19a2259471849c3935e377c0bb89c31c76132c26484cf1c6e38e472188bd0cd2274e15e8e2c9387131c0bb8175089638dc26b85f11c7d26be0da89ae937f0b0472049af836226fc4d78e3a937f05dc03484cb0992133c71b8e391c86022c1f788bd0ef219a403a9014936f05dc4db8077038d26de0818101099613242678e311c6e38e47218965117926be4d780ff038d26be4d781c6936b131c26884d91c72390c04580dd067e0ae471849af82ea01a4263844f1c6e134426c8e391c86022c06e89ab868a0cfc71682b71c61221e16782d51c621ce4720488187da279a212c425110238c2212c97b084a06042308bd901de132427b88870f56091a212c4251c7e11845ec8e3501fa03bc2648469218a38f400c84f7110a43fc8e191c50a9a38944d2c23d02fd10962308bd901de132427b888521fe10948e1488192f60ca40328083099203bc406888101de13244d284f686530c941938329065a38bc7168e4304e640aa4d2c46117b126861358e2b133f0b2c720499b899e390a4ccce2b132b0b1c718498b81fa38c422a82c71c8121fe43f88a9856e38b243fc57b1c860d1432c8cdf0d1f0b0c715457b8dae15ec3478e248f5f05b41168e328d1f118471a84d90d1e11a471e887f10e241447198195045a05b22bdc97f1c8606c42bd8cc9198e1ebc71881eb1c561dec71982b31c5a0e1c39c87530ac61f263d88e3e8f5f390c26c868f08c238d41ee842721fe221438180f109f91a3e2a6868f1c4a15ee11a857a8d1f15540dd457b81f606c4454817e884b15440ddc4691c7901e603c8e3d03760b4471881eb08470b2c715407980f2108c2b8867909e611aa03cc01f01f6019c2658065009e1a3c00683e11c72262c03c84e9132a19142128e2d068a09a406e8e25043a38cc6eb8e310f5e20243c081950f9215ea4cac4cb1329262e02784cb1c8619044c58995885a15543248e2493171a3c00880fb10e241448628649030238943e2c55502d51a3e4c58e430c82270c37f88730f8a1e0415f82cb0d1e38b4715861f131f09ac3dc498b81f6132c03c8429084e19142a685550aa238b47128e3f068a08d40d884ef1add01e600f84cb10e243fc828888500f21ebc4c58e308f5f03ec033833f19a203741348e3f046638944f7887880f321c43d780fb09de38fc2a8878100f215ea4c5c0f10e0e13f24c3c4691c81260e27391ca92ff119c71d497d9c5225ee1118e3292cb19a432b8e2d057639024b1c2cf1bbd25866738e2e92bb0b147154959903a03bc0f58181048d255e15f8e408cab19546844951a0b642044a7c05702b1252e51289498d92294a2b2c6c5143915862b0856504e9250607391328e671ccc5ac493f9bd6329249dc17d126f1dec2b5491b923624dc550812f153524de095812d161d246e50f8a0102622862483cbd91d9912964838ed1094a38ea483c4ab093638e2257c18b02d9024607284a1099212bc04847ef89da1fba462c75f0ec6223e135829e8fdf438c334803105011fb6110855502d91eee26584fc8ceb) (ReplayFast.packedGroup 6 0x1840758001000a000c01d81671c5620248708ce310ea18fc4138e370cd2390c01ec4cf0672440a00ace351c6e0f742658065011603ac00784e7002a390c01e8e2900ba019c07e8d39160638b47178e330c96088c6fa89c280bb022c27380151c8600f47148e371c6a003c6648cc71bbe01a431f864b1c5a338c19e8d391c56017467382af1c5e00b45ea91cb0dde3892034c4cb01d6068c470403d801e01e4080803d1bbd00562738e371c6a13cc007833f13d6377c237846d002a38a4080803d9a72274a00ac711001e139c19f89eb1bbe132c0758cc9198e005431f88e10302062c71280690aba006401781210ca2412200ac03d07ba132c03280eb0de238bc719808104460cc48819187226e46a40c0818b1c4a34b42ae8e2d021200520cfc8751c6a03ac0d28e3700ca132c3dd83dd0df21c0c2148e430c7e1bc47178e330102088c4f3881d033d06960d280eb1c821c1c24784fe834b09040758455088e377c71a81a523521f843d5897d048d210607584f31c72129426484f68af713b4007833f13d6007c2bd442f867e453a1e5c3cb046238ca1e5c081066613641e5806501d61fdc8578d2d106638b21e5c06501d6136c43a880d0fb6003c664863f104e368c21680051c4a15348db818102fe0db409082c913a238ac8408e5a85c70cf41ad82f709ce10bc71c90fd10da446c37a8e2f06661aa404a82e3079638ca37ac3111a5112fe1999096885f18fc2178ddf097e34b471644bf8a2210be00780791c5227e42128e3909ce34e44f58e2d067e192c721423d897e109a119c00f064a0cb44f58e30817342bc197400f92ae38ec07582331c6e10bc716800f099a38fc11e823b046e38947138e290172377c0c5884b0582414472087e110810a968d48e34817308cc71b8cdd12ae38ec00784cd1c7e08f471282371c5208ec4f780eb031e2cd2007ce3312ae38ec07582a51c1a377c05c86f51c5208cc71b842f1c5a018c10e8335026a1eac0078e25048e114c6fb8e3c801f10bc716806312ae38ec07580b9043a0cd4881913f046638dc153800f08a6359c43fc18f1c7902e64ab8e3b01d608cc71b842f1c5a01fc05c8e27047208ec7128e331c7e32e42a98cdc908346a42238e348deb10bc716887f0a230af46ef40eb81d603bc6fc42a58c7e08cc71b842f1c5a036406b82a51bbe115472086430dee390a247c499091d0a96288842f054a38b2288c2331c6e10bc71685110dea38d422389be8deb378c2178e2d00c608748d487db219e203403f80091c4e059c11c8e248a2308cc71b842f1c5a11444df423392ae38ec2178e2d00c6087406c80d7099608cc7128239047a08d47198e271c7e38a419a807f01de440c87f88411bbe2e2c37c85110aa238f44c38e4319ae18fc37a4cd788520b041ee8e4108ba38d24c3c9571c7621046ef842f1c5a018c1198e25046a38a407784cb0472389c03f821d1c660cd4881913721fe375c32591b7000a10a2288c42f1c5a08cc7128e33066a087411c8e2700fe255c71d82351c5203bc11e8e3f00c62e2c37c84cb220643fc06c80d70a2121064ab8e3b099608cc71282391c4e01fc10e842f1c5a018c11a8e2901de38cc19a910321fe08f471f80d901ae2e2c37c886b1c7a1544288c42d19ae18fc37a8e428467255c71d84cb085e38b4031821d0a2238f41198e2901de21042ab8e3f047638cc71389ef066a01fc8818d6721fe062c6ef886b88d2117c720886b1c69210671989571c7608cc71484cb01de0b746ef85111c7a10bc7168335197219144c3423392ae38ec265842f1c5a21fc11982371bbe389c71f8e3301d6155c420451192ae38ec265842f1c5a15542888e2910fe08cc6ef8e271c6603ac420451192ae38ec10e80ef031e14443f64957885e38b470889568fdb063c3f64e119c1a119c6ef4e0f889a38da706c42f13a5380607680e91bf338a403c8dde9b5f197415749b3831a38a2217c42f1c4a08f47198e3f1b5e26cc6fc8d0c9b5f10bc71282351c5203140c08daf1bbe43140268e2b034e0b2c4c38e3c9b5f36bc217c42f1bbe06444d9499f901221d4216442f933e01e47148e010cb219747218e37085e063c0dd442f80f238a44bf80ef085e38ca700c2ab02c61196720846519dd267e06280d719be0abc715801b218a0604700899e9c1713647214e0180f238a4234846108aa119c71e8e351c6e38ec3f69053238926ce06b8ddf1366337c69449b39b1e390432c8e431366389411e8d7c9367363c72086591c86197471b84d91c0238fc11b89b31c51380671b85570c7e08747004e09a0a605b2700c16d101221d46d14df982ea031406b90c5003601341578e2b0cb2267a6fbc235034e38a26f1ce3d0326069411a8e289baf068c7148235032238926d7ce25046a068c7144da38aae10b24d9cddf1b4634a2217c21d0672136421785571c7e08ec71389ef00fe359a217c4bf136602040068e2f085e18fc6734da39b1e39046ef80e701ae09ac6c08cdf1c6e18fc32c8e4309b2238471a805b0c621ee26c7c2d51bbd35f63e48e329a9f13b4140473984e61ce42324d4389ce38fa67fc22d1385119671280791c5225ec07e833d1c82007c03582af0c7e1de467f90c503020704755846508a638d471d8e3707ba132c214887120a21a9c0b681671c4e155c0848e3f006608ec30d91d713d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c47008e31067e0cec0b78e431c5e201c32580b880e7004c08f8e25000a04241a18e331c5e08b43714013801638fc05a8e37023e3894007854d0aaa38f400980eb033e38ec06d85f08027047c71280691c5a004c11081dc802702d471b811f1c4a155471e854d001638fc00281090026390c24284ff1366359a009c07300d238b405a8e37023e389403080050c9602ec88190ff227e004a05dc00b1c7e0084013800f010638e427382a480e7002c71f800f01b617b2034c00b1c7e01a41a08e2f0102001419e8e311c02047c7128e33045a036c084800f00e638a4225854d0bd901ce034811f1c4a036c0058e3f016a38dc039854d0cbd01ce034833d1c62380408f8e251c6608b41a08e2f01020014084912c80d301cc05a8e37023e389408484651bbe01a431f842d10e241440c8816a80e701cc0058e3f016a38dc08f8e25000a00b42a685551c7a02ec0b284651bbe062c71485f309c238e42578094817702ec6ef8465826a389c092811f005e00640108027005a332466382af2092194c23240bb816a38dc08f8e250aaa38f42a68073001638fc0cf80050212123c05d82211c5217cc2f1465f8aaa23c471e44ff89de23c2270c4e72081123e0058e3f005e020c0008e39236e139c24887e3093227a2039c00b1c7e067c05a8e37023e38940108027001e38ec03984e11c52037411080ff1bbe062c247854d0aaa17c471e448f816a38dc002892e833f0084013800f01be03ac06e84e11c75002e0058e2d005a123c7008e31067a067c257c63f055d123e71980b51c6e042408f8e25045e155c002912d090a3432005c2b71c6202d471b84af1c86192c247811f1c4a08bc2ab80050212067c005912c891f02d471b811f1c4a042419d8e2f091e21e2257c2b71c62047c712822f016a38dc2ab800502120cfc257912d090b00bc04184fe8897063436f42e590d638f2152c49701b9067e05a8e37023e38940848021004e003c06f80eb01ba38ec27084dd1c7e23dc71c4135823e07248be836d071d02d608f8e2500c2001408480b5098e13ac27284df09da38fc71c8e3b1c8608bc04180eb09b644b43e385531c7a11142288e351c821bfc34040b5823e112c82887e1033e377c05a8e2d026a38c402e819308a2289202ece012352017209ac02d001e04d419e801105c902d60cf8ddf089641443f082b9054a38c405a8134833f112c40487c700f2113c22484531c5238ec71a8e3d1082067c71881350af6266a152c11f05823904228844703260a92225ce33023e38940848021045a35d40b3854d090a377c0c9818b089611447148e3b1c82259409a865585a638c2242c07908a621fc7144135823e38940308005021200bc242833f067a0cec7218e2d1c6638bc1168081026a440c0758e3b089611347208643065e42bc22788071bbe064c466448fa1660cba242c11f1c4a00140848021004e003c06e89eb01be04046ef8e29031608840b38d6720a200048de42e59c8619a41574135a1c244fc0b7886f065d047e09a811f1356390a08fc135066238c419d833d1c5e38b41728825023e18fc197411f85ca209409a83311c620cf4716833b1c5e047c4198e36823f04d408e8e33023e036c017828120c21f22172c11d1c4e04d41988e311c660cec71783ab067a38b413280db000a00bc88d82e50d5212dc71c433192c601e474041dd9c5201e428841359c660474713811f021200b4242813510220cc427784e903ba38fa198c485066238b4090811f004e3324663848f0caa3904328c00f05760b0471889eb1bbd123e37b848483bb38e40ee83ab091d13fe6c48e38826b1214257811d1c4e08a41988e2d00c601fc090811f000a0084013800f1992331c09a84c701ba13fc71f86510996132471b8e390ace197c45e4651890a0474713822900fe00141988e2d00c612bc09a80270042003c26380dd09fe38fc71d80b701fe157671882b91bbd13fe26684d71c7638dc0828b711c6112be0108027001e037c07580dd09c638ea242c021004e003c721848501be03ac06e8e3b09c21f22247c3351c5d004e00982a6890b390c08e8e2704520cc47168063023e0014017802d066a38bc13283ab090a0b943548e39208e1f22242c07f000a446c8c384d909aa38dc82e8e38866b0ed417a4331823a389c03f8121023e00146648cc7071205c43a98e3304520cd471b806500d2069472183311bc2136471784850fee098435544858032037c86288871bbd0cd6719811f0242332466383890ea605ec01786631a9e0a0472184eb0f910346331866b0ea501a601682ae800b001472183391c65001608480d109da13bc2748e371c7e38e40028e250aae21e482991c2800b01a46648cc7023a04841c48e331b0e0012198c36d023a0ed2068c069064a009c016800f01a20bd471783271c6227ac6ef82af0cb22752068c027064a0084034802f003200b46648cc71cca034415781a58cc2451a068c02f074201a41928109001e0484092852d1c4a12dc7138e390dee18fc3348e370e363352034ce2d066a38ca02ece35088e289201dc4cf09e638e425288410d520f7c2424011899e136426a8e3b1c6e38e404580d0800b0cc47174003845a0184075818b000600143ed91372182433c25781670a9a0024008803d1c861fbc71b84cb104e270c31f8960800b03ac8db4003845a) (ReplayFast.packedGroup 6 0xd1c12b810680d304040e3403b836605fa010c3310026377c718803b1c82008405c8e2d0cba34b2010c0e7007601a40108e43016e003c0358d39160624ac043808b1c5e389c71c86a913260eac7194069816e003c0348e2f01120352034c0131bbe274c16c8e3700f2004c6ef8e3b01d638e487e886d17c202dc01d8e41001e01a469c892b1c86021c19986a909f6389c04a81d3132504d64e1811fa27e0cba075c0b7001e022c06acd3901cd02de71b80eb01ce047c1aa87a70076036c06a80cf1c82003c18286591c8604d471d80b71af904d608f803b1c82004c6ef82e31c7e0f2c37a8e2e823f00ec06d8e4106b6004c6ef80b91c5a34a46718691114d03ae01d80db1c82004c6ef8cc901d622841ad87190e2e327416482bd1c5638b414d910d19c503ae0098ddf01d60c6469440eb8026377c6648cc7115638a416482bd1c6638ac7168311016a38ba03cc07901cf38b405cc0130a2101e631f80131a5a377a01dc0131b1d005613a82ae8027005431f803b0025013e1f08df48077039c72080fd19dd00560738e41003e02e47168015018e03243284015807638dc0738e41017238b4322801380f20f4401d8e37002a390c0738e41003e01e47148067001e004c19f816f1c76037471c80eb099613bc1f08e3f0852089443890ff0f56221412384f703022f6402790c48173005472180e7134237a201dc0e7002a390c2bd8a1f1c6100560738e41003e019c00280150c7e190c3208e2d1c6e339c717844f1c7603ac26786ff007638ac026826b00660f6c1f383ef1c6a1c0471c403b81ce390400a86411c6e262c0738e41002a18fc3208e37089e38ec3218e2d19ce38bc00f800f089238d401d84e51a72265200ac0e71c82005415f8e2c802b04d40fe80b91c6e136400a8e3b08b638d41ee842910ea019403c8e2919ce38bc199897b09b638047188ce3023d04d605c80e71c821b5c00f8067000a19c409a804d04d600cc30d87790cd904d636b80e7017219c472080151c7638ac08f87391329047e0738e41002a38ec22d8e2b017238dc26c8e3507ba10a4436911b01fe007c0078e2f1332098c69c833d09ba141471c835b05ee12fa00ac1351c7a02e471b80e71c820b4471886ff01d6117c71a80bb1a1643fc71f8885002a047a09ac16503fa02e471b80e71c821bfc07584d900ca007c03c87bb110a1f1c87f8429085a0f842a685510aaa38e471f8e25026a139c11984da82cb02e471b80e71c820b4471880fd0dfe03ac26c86d7003e003c3388d3902ca38d422f8e3d0f76221487f8429085a0f842a88d431c71059605c8e370dae039c3388e41003e003c1688e3101fa34e437f80eb0176342c87f8e3f110a139c08fc6811c7102e608f8439023e039c72084df1c761bfc03c84eb017231f4229860281731b5c08f80e709be02e403c84eb09ca05940c787a70d9e1b2c366821b16a631cc5ff8c7b15ea0f141428611094a18a20c7c6d72225059683b87bf23b902e608f834701b6039c72082bb1c5a10e405c411f81ce390467780e71c82007c11980791c52019c00780fd160634e47178e2d0102099471980630446113c71d82a701d644fc01e40e7823e0594718832901ce38942338e3b00f238a407581bb0223132c110818f0aaa044400682de8223063c088416580f238a44fc819302ca390a0c9c4671c7601e4714800f0af605bc71b84251c71059623084671c7601e471484551c6e342c2128e3f002a38e2073c97f02ca039c7188461033e064c71f85670029067e03c8e2913ea38e20c9c0e71c6201e471489f9001e05bc6858e4282df13a419f89ea82cb01e47148005001e05fc4d781b51c7a11542338e371c76109471c813501ce38c423085611c6a38b41ee81651c7e154421382b321822564715416588ce38ec03c84551c6e38a42128e3901ce38c42308014826b38a40078225043e38fc71384e711ca1792073c0e7023f115471b40e79a1211a4454832900f238a471e84251c720f7426580eb034e044471280e70d1d044611085550479039e002806701160134135803307e6332466386ee8177132c43240b99c620abc13582c71c55017669680b909d638c405d82810a9a159c712819300ba1f6c86787ae817703ac01883db07ce0fbc71a8e390992339c6f48e2f1c861c0c38040b988a239046968654816b068c073805f000a003c8668e31067a278400880b19c860b541648e411c561964671407392f6091a010c0211c623904233896280d30d1432c8d6c8043390401086591c5a119c288402189c6390438785fe80270414217400b9bbe004c010800f00160cfc05b40218116007c71c8e4109a2383a009c06b13a5002e4b18e30800b00bc05a8e37026a389c00284c709ae13442658e3f1c7238ec24885091ab1001609a8e27023e389400281090042009c007800b1c7e004c03980b11c86121427780dd00d238ec081811101fe38a47188ddf03163702034c0b11c8601a4716800b1c7e008401380b91c5201e4668855c817301cc0588e43090a002c71f819f002601a471680b51c6e047c7128061000a042411082dd0dbe440c6ef818f21fe0b92058c073001638fc009811f1c4a01a4716819f000a02d405c8e3680e7004c0348e2d016a38dc08f8e25000a02c40398e430173192c65c8e328163004c0348e2d016a38dc08f8e250212)) (q (ReplayFast.packedGroup 6 0x1ae454a47e38d7e1adc54447e194a61afc52c437b91260dea3edc7450e7a1d2c3a890588f9740c41dd83c315a11f263a787450e961d4413c8de11d5a19ba3e3cac90f8e2aea070cff51ff63a0c70d84a101c11f1e56483bf16d904ee09d814b006509160b8913a843f087c12245f18d8a17c2272c76d09c9073e3bb81ce89af135c6d1411181de04422d8c7610b610c2635e83088c83166432045678f86159a2f2c7c30bc908ee28b823a85bb055416e479786261e5a3ddc04d03a900ee11a803a8f67173c6a647af835a238a3d5c6cd11811e161aa88588eb3160c89045518aa2471a39cc57f19451c6e03e8b38897314947b84239847242b207cc0f909711c660158cc28e2f1da4620471180ce46ba387c6b913391c062e28d168deb03b441440bf8d8a02fa089c5cb02251bc61b5916682d31f2c0b446ef8f8244aa371c0f511f11a4607a8dc48d1f015c83e424581c60912343c2af064a359a007c317001d1a060bb838919c919de3a18e568cd71ba421c910c8cc7054409f867c8cbf172c368850912f1197623384611a5519562e881470ca3166464d464b8da2106c8bb8d9b0e9a186472890cb21ad15862b08ba68c8b004c2c44643855e338c30c863686b31f041ac86cb0d3e4742320c14b082e151a314c6151b1618a4336462b8d423522314c345060909f6155827c8bff1d645e845f3880e150a2bdc5c103a21a1a2b0c7c30af615845dc45f18b8632b22bdc59b0af508963ac82248af715842bd456988761ddc29285688bcb17348ed457ba0fe2ee22b3c5c9222115861ce88371479157612e860a8a231b0c8c644ff8d6e277227dc4fb192a1b8464b44fb8db61b7464944eb8dba2a3a273c7770ad905263ea8149210113963098d5089c30f1404785c720320c3a26dc61d05e913562098caa897f173c2a144af86be0eec1bd402586c20092247c369102512160bb88d7054e37ac7b644658bae4262229c25707b1113e009866e860b13bc37941e783ce0c12225c19b13b510be3a7836d06d6355c6cd4427926e356c0bd8c6c884b0f141df8b2e8013135400443ef9a7a3c221f3c01b005a05621f0c14f027a19f21efc0f501590f2e25b84bc87631f0c6b543ab8db622da1a1c2db01850cc608d90c284eb0d8432788b282e710cc3bd85250ec2105c22484471bd60d5c0b98b5b04ea00ca0ffc3bf17c607fa197c05121e502a602880a8839f16340e743298cee19cc36b8c1c83cf0afc0f3430583ce0af41598dfe85db00b400c829c85cb318c63242e382ea0da41c742df8f821b3c1aa872685bb1d448cd42d38c2a1a548a042c78f4a1312160c8a511750aee1b0905b194a0a440bd8032854f015c02681c2854b00cc09c87b884c70d845ad42598876362a11ec5c90c1508ee12c8608844b171411242338c7a4492112c12d17a107f6017801d02ad04be096812f1571067e6e6819f0af2305a0eed1d51849074e04584e7199906ee3d183d283430e5c5cc419f9b9a312a0c9c5092071061e0c38a86831f08ec3c2418b86d243520c3c9bb14c105be1cc8a3e82cb1d0c3a8838e826b44243099104820f035c1574103a3ca2e3a075c35f0d720f0c14483b105b63a6c0fb837a81cf14948c740d5878a1b2404785c71d21030e35b90668173104475140b7882a151c3a68caa816b1b4c2c440b18f823272053c7410e862f5a04ac52316c901e62b9806e80e70ef45b6406f8a3e0fec2e1853480d70a440aa838280d32bec2e28c2a80bf4604615405d81f2029a01ac6d51a5d008686987b280271d3c3a0838c8023061c0ca81a90341003e07b805301562e542e98bbf06b5002e19e826b19c60d6c453915700b6420414c400987be27ca002d05d0979000e3bc838e8003004c6ef89d30002004c6ef8e3306560ce40588e308003001471880131bbe0ae471680051c6200040098ddf00062572002c0010042004c6ef81051c76274c0028e370026377c26684cf1c7e390c334805c800b004c26584d909ae38ec721800b1c7d000e1358021018e004c6ef82af000638c41698e411b0219647058e3680070084063800f020a004471d8e43099619a471b40019c6602e471680030012000401a8e25045a008406f80131bbe0cc471881011c52062c3fe91b6800700d4712822d0042037c0098ddf00be2034881881d21c2000c01a8e25045a008406f80131bbe017c002800f1c76040c0828e291c62212c4148e2701862502001c0131bbe000c4db403d84d62202001c0210026377c01a8e250202000c714403581ce00d40348855004200f40808e29020a004c6ef8cc9198e34b41c3897b1c6601ac1d083cd0672390c33481a50cb21564239406b8026377c010803d020238a471980b51c5e34b4155835305d901a6010803d020238a440e80df0026377c0d18072807b0cc471840358026377c4db8e33004201a471b8005001e05fc4da81810192031c01a8e2d007a192c4f88e42807b008406f80131bbe0ad471581011c52088c02f88e1058238d47208d9f026a38ba01ac021020238a411180691c6e004c6ef81051c760014007817f136a060406f805f1a5a18fc470806f1c6a38e401a862b0fb644dc7218855112a00f2034c0131bbe01a422889d480d30014007817f0042004c0348103038d01a6002800f02fe0084009806b00d238c2035c01309e60014007817f0042) (q (ReplayFast.packedGroup 6 0x13e027816b02ce15541168fcc809f132c030880921c221d404b855523863e747d9804f1f89025e0308fb91f423f34027c0f119fd0036006845f00ce18fc156804f099602cc4048875012e135c21685551ec2400c07d81d2816701ec330800d000e117c02688c504d6019c05980bd109a06043dc810f23c215546e880df1e95043e67e80df1d4902f675a8f61021606243e240b38d4e35ec0c08555109a3d82027c07b0cc20ab431f800d000e117c224804d118a09ac0338db91eb23fa476781890f7210243198413017a037c7a18c5d044e1a9c40488751fba13240858fe90312019c02785530165013e0858fe90312019c7ee804f01673fb4277823711fe02cc0728e7a809f062402740df8812021c6ab8125209102f63bc816301121fdc1c7404f8b5a05a2006c00708be112402688c500ce0884006804f22fe339c31f807b0cc202f40c1880921c221d441080df1fd2112c0f681fb1cf60c5488740df8c7e0224265809709ae10b41f485552092260c80140bd9dba3b3c26587ed0aaa267a027c45f0482058c003804f038207aa027c007009e01f68408c08809f117c1208163000e0134497863300fa013a059c0971f2e3f0c7ee84c90ce9025e265820a80fb03cc18f407b8ef2001c22f8449009a392447b866d03aa1e9c36a874d0c361514210404f83824312006c45b08be001c76b824102c607040f582a11cfe1f9417b863d1129001e22f844908b609ac02681b700fa013c0b18007022e06340068ffd1fca155403d8139026e0a7c20988df03b501ee08b8f471b96046c1b6826b009a431415080c71cfe337c0f884e713a2282c09e829e801b001c08b8109005e009c03e804f0442117c224826b009a019c0b390e1104200347a189db043e07b473d910f01e60a84054884308260a7a006c1090442059c404887501de046c08b836d009a231413584cb00f618fc21684290aaa00346e88111034a255c80381eb065a3ee203dcce71d661a1a003c26b00ce07d4057806704d607d4027807d08be112422d804d118a069c8628181000e24dc04380cd19be18fc06f807b1fca3fcc268832a80f702cc042807b010e01348628181009e01f422f844901de043c08882f7012d02ce0668cdf0c7e0214043804d218a0604027807d08be112422d80b3017a0cac7f2814505ee043a195c20b10e241443f686a71e95082e21684230aaa3fda0a2c0b3012f39ec7ee8f43094207c44298096821f033466f8087009a43140c0804f00fa117c22487bb18120d6c8af81450df2082c69f8f43021e2cd2105c085010e3a147fb8f4b094207c449e40df80ce013413588c5034e001c49b804f02c6037c0b0c361071d044611084cb0222359c0878f4a81bf124c14c4007809a431431d806704d607d403e804f0442058c03081b708be112422d87450ef223c467382af1bd2033406b83250e42355c01981d5053e0f6c20282f711ca051446f816103b61c6c195800701be132c088820b0de9001e6db8ff11f2e3f740038f42865725047d741a7809a231413580670182031c4ae8936809f01f4224804d118a09ac03381a7009e06b40238115071207ac0608d97126d013e195822308b60134462826b00ce346478e8f111dfe132c07781eb19c6060431f877922c632ec0fa82471e2e013c4104957823604e44e8829e834f069c195cf05009a23140338047022a0e1c1c48da7018200f20d3c04d118a019c0d38047022a0e1c1c480c101923e1401e41a788923c4422d8f1d00fa0cac11180ed08be0134462826b00ce01942658957034e25763bc8cde92b306b408a90e702fd069e11180ed1a323c8c8b18cbb034e24dc123807b13ce20724abc04d018e0d0486280471de2060404090ba92833ed40888fb881bf3f2c0888fcc80fb117c0db8f6108923d6403e81ad1dd615540c0845b1eba132c02688c504d6019c06f893b9bb60f4206fcd4b0c7e1de4216887120a235ec0b58f370212021c49b407d889206dc7ac845b1eba132c22f8f611a960134462826b00ce07ac86282a11eae030406380df1cd2337c03e8779126e04241b68115022e046c7758f37034a15541138f65065a44b249bc8811aae0df414f48f791ee24be135804d0f7123de724861508921882478c0fd19c6011c00148e584d601340339065137a452414f802f0c2e1b4c41948e38c1608dc300407180e214545fd48e1877e0eec56148cda01a3212460d091190122d62b98a68901b203460148b38d2a3922254c5d91721126e254849b0d59012e033804b239122a61dd8a9c914b43d42e285c315bd0f8e5af8b6707c62d82450c3c51645227e2678cae912b3e7c73f82fd1f69224e06b80c5046a22d2260c4c11baa12ea443c4e91afd21fe29481568b6f463c3a685b690f3166405c48418eae227a096c12d11d904662c681770382210408c881290df09bc14f486b986a1aec5f748658bc224ea18dc0850635216621d875890ab116c41c484b8d6e1aec5bf46fd805e00740af46fb8dfa3b1437d8ec6824f05ec09348298ef620a2420c177038220e4025815e90674324876455b889a156a105c6830d4a082a414c1650ad9209e066893e904b14942c9412d911a2472095c82515d204b40958b8e904b29ac50b8131148120464459152901b171c57c48078d7e2dfa3fecbed0d6e2fba3fbc74f06da43b23f1c7e31516) (ReplayFast.packedGroup 6 0x1ee430f80db08ce001c03e8f1f1e323c2c7778e8f07ba14cc022840310d2218c130880b0f621aac78d8ee5007a002478a818f208e09440178d36807b1264348882f007901f6072800d08d2070401f804d04d61ee46f48ce70c3e001c26580f1009e3a547928f0d1de601141ee8533080621a44338261110a1aac27b8ee9093212ac3488e4c809f03c413582af064a1c0c02788890fa20d3417b807c81cb09ac01f80df9bb602f201fc03f04d6013434a829f0cb6058205ec1b707a102460e7852b217100fe135804d0d2a00340d687b8801b0134462826b03d6431415080c1018e337c3bc800d070e024434a865303aa01ec01f89591682012a048c387009a43140638cdf0ef203040f58007118a09ac03380b3070204544ac8033087602445a0400d809a43140638cdf23060032059c04d053e1854599409387e6193a01fc79d22fe0c7a01ecd3d07de00f4723400d809a43140638cdf0ef209ac006803f0d2a024a041c92b212500fe003826b007e1d3c1b08b32807f013486280c719be0304033803f0c2a19f408b807a807f0134862909f018e337c3bc80ff019203044268007118a09ac0338b330ea60e04092900b00960cc40ac8435041a11ac33684970b4641dc379400d809a43140638cdf0ef203fc06082a103d6213400388c504d6019c00686590cd244e4330846b16660d840d2900b070232ec198815920e6168a006c00d009a43140638cdf0ef209ac4598092807b12ac78a400d809a43140638cdf0ef203040338d1e800f0134462826b00ce11842248007003e00340f590c50542031c66f8779007e024401e8083001a013486280c719be1184003801f00ce09ac01f844900f6392402690c506b2234a048d0c5018e1d1c89c866c810732ec08b861503aa0a7c0a081cb0daa0c7c6c284da807f0db41b08d57053d00362308007003e117c224845b009a23141358067030200fc0598ddb19ce0abc6f487210c76036c19286831f0a03bc3168409082610546ab8dc71bd6042405e81b7071e00348be80910d22020c37f87071cee3e547808fa901ca025a041c0910212060406f808301da03cc11682d11ace039473a40f385a23e9a076c2d11df9037e390825b119902f6135893b0167019c0268461000e007c05984091bd61de401f838e816701343bc803f04d6024e14f87b906fa0e3a041c08101063e6a048c4cb099e13247ef400d88c200348be403f88c2001c00f826b009a019c0d6803e80f709ac448403f8f7205c46ab400d800e007c22d804d118a09ac033803f00f60a7c31684091aae0494006884d218a3514063904919bd00361358067000e007c026807b053e355c09184130c6601f4006845f03821a440018ddb19ce0c7a03dc07d04d6013414987b8807f09040068007003e117c224804d118a09ac03381c1218a031c0648cdf1f0a1de403d866101be0a7c1b0803e80f73924497403f8ea6049401e400d800e007c135804d00ce0242003c45f08b609ac0268067000e003403d8ed71ffa3c743248f5d033600fc7a38087012304746ab87b8807f116c02686491eba3f2c1118ed7118a09ac0f7803f1cfe021407982a10122076440e824301da3ed418b800a812307bc0868dcb03ae0bfc7cf83a10682339c26d8680807f07bc08680e3007e04cc19b87ea80f7001c497807b04d637a4330863f0cce024405e844908be001c00680b3099601344628067082603ec044917f1aae371c06f8ce51d263c5c77f8ee7084603c443691230126392c18a8048812700fc0fb809281f709ac03d8de90c7e024405e844908be001c00680b3099603ec0438085021e3a4c78b8eff1de23b9c725842301e200fc17e81f71b6a21b2087c04d01fb19241e840fb881201ec1358de90cc2024405e844908be001c00680b3009a23140338d5701f60484057904881f7355c6f486610c7e132c0328d191e2e3bfc7788dc701be020c21180f1064e3b9c87f9103043a3c9c27785ec80f7024405e800d000e117c22d804d118a09ac033872100f6339c15780cd018e036c7c290c50f7218ec31684151aae371c0b88f231e2e3bfc7948ef10d521c0c64b8c570ae630d205ec007017a03ea077c3e901dd03ee1f4800704d6013403d82af01b61ee4077c413092102f64438413125d0246003826b009a338c3dc807b0812104c62e804d08be003407780fb000e09ac0f587b9082a104c20480fd00160bdc671807b0cc218ec18b8449118a019c04886f9017a096c32480af02ca392c78b904909ce12843ec89a88123019c0878649015e3a4c7258f1701be00fc77381f70121043e6a58eb51cd23d6c06f803f1912024207dcf610c923c8a077c007009a09ac3dc8413081203f400582f719c601ec31f83170892117c00680b309960fe412080ef017a1be4374849109fa221444190ff2246108c43d88ad1cf902f6026826b03d61ee4204833d1d5605c482686f28167116c0268fe51fd23b3c78886491eb23f0c077819b0446091c40f912307a203f4005831705ee22b473d404f899e1c0c27e400d800e117c224845b009a09ac0068ed71ffa3f940c4855523c21ee44048409082621d48e18ff3110e392476982ae801b001c22f844904d60134033800d1bb6339c1578de9019a031c06d90c503021ee420484131aae1244084804f1fe23ebc7cb8fc3099e03c404bc22d0ce9)))) (q (q (ReplayFast.packedGroup 6 0x385c325464f84920f52325c77909fb22ec16088a709fa0a72324c7c1003e19e416291cf01b918d6669839b016518b606280c90bd108ce1b48d851256429c11941798ef20e341c782ad02f235ba2f7c68b0bbb0e741cc8a388b5b1d8411783a0800f001c237459b8a0a146406e452f886a14bc068459782ea0e2a2aecc1f1b4106168028e1f1e4a3b7c0c28cd285ff007417f455788e6439486245558f7e1e9c2f7871c89af055426b440b8b9e10742a28543081604ea20ec5cf0a4e08bc09d841d0a95154e2e8874d084615122a8cb170ac114fe7b385448a7311542a445338a6628c42bb8b828a6715cc2bc8a328a030cb41c644fd86d60e3227bc5c5157500e68519095007113d60bb8165039d139e121855d01b908b61b4822d1b09045e08b81e889931a2c26444e58ba21d4419684171779138662485771509136e09f845489b305ec03044d18d921382264c68d0992134226bc1410065132647384c8844b147c1124497855a113c1e8423b892e08ea227c779067e113a269c36d232113461ce8a8a899f0aac89844cd8ef2132e1b490a91b0913263468c7689531de4337913108721bca1bdc51f02620dec29b44a18b8a2bca24dc7a70a85124608b8158891308bc0fd44858afa2092234c7c31a61087e36d821e87e722bc3e988b683ef14941f9403783ee00da100c2010431119e70e81911e45116e02d866481ef03dc05640e59b320392030cd9900c102ee6cc80ba8123366404844559b321a3a09dcd990275112e6cc8826848b3664122442f9b3220ca214cd990fed109e6cc84848847366433141499b320522210cd990c9505ce6cc81728807366421742a59b320a9215dcd9905750cc66cc833087ff366433e43f39b321ca21f0cd9907c10fbe6cc842684eb366413a43eb9b3222021eecd99127d0e866cc9048871336645ce437d9b32134a1b8cd9922910d9e6cc91aa86cb36643ea43079b320c1a1a6cd991cf100966cc8024868336646af43379b320d92196cd991bd50cae6cc8500840b366410243279b323042192cd991aad0bfe6cc871885fb366447d42c59b3241c2128cd992089091e6cc902881bb366406e42439b32404a019cd99006508be6cc900a845b254c1c742278be2408a04bc0971b55088636a80a50641087e3eb86bf09121c2a04bc097117108760168370841b0ba42e980a504160fac1f988d4841736647fc4201a1ba086a0fdc40b097d07d66cc814f06cd07c63df87f283df0aac5db41db822a05fa0eccbeb02fd075e33d85dc83a7147c2ff41a78da206962e58c9e833f1f0c88c419b877e15ea0c7c6cd0161063636889788313166c83f41878baa1ea20c1c45d0b1105b605286d5064505162e2814482d7054c8468e5082d3172457841678d6e1b6438441638b820d220a2c5731b2504ce1628e068247172472f40eb915e22e442787ff100603aa08ecaad07862c72088c3bd077e2aba087cf7f057a384a085c6d10836173c6d94109824a467a07fc6a1082a165c31a87a30f4a332a07ec49b0e1103ee3a087430b2e2f5a05bc599016d03ce30c826b0c6d03c65a38573167d03be5a891de81bf037c29f40e5810e40da06fc53903f607bc72740b389522e6a04bc7ff06110206047800080ff08bc2ab8e0909ad00ae015852e801b020403f8f3e801309ac0268007001a1a54004829e801b09ac06f800c800f00340db826b127609ac00380b3001300240b1803c80cf125c30140618ef615b46d287490ea202ea006c26b001a37a4673804d055e031c86287b903020c9406d80d71bb600240b18007054642041d4892b05320f440b280e51c2e06ec11f824108d2096c2a3867908ce1154350831f1052023446f85eb093212ec23b8067119a03bc04b81c9044e13ec03080ed0dc2314a033c0f300ce03c48008fe71faa08bc2a8905319d103c607d8fa51f7a3b847e88fef010203c4085822d0aaa132c36f40fb8aa62e441cc8c4a80cf03ec38180672122311a07dc0fb1f923f8c7e98ed51af20ffc3cc880081f708bc2a9816d10021e643d88ec91f7e0ffc7e040f3812e03cc3818fc70f623fea079cfa70f623eda04bcfff1f763f3c76f8fa3200a03c408584cd012d03be46687cb01de13ec5dd8c39161204c476f40ef8ece1e0c47688f3101e23243ef80ed01de1e4c10084e5160903be8848c31160a1c045d940ed8732158205ec5910b92152a05dcf931c0501f60cf818680cf15542a98fac801b01340068695131d01860308555119a154c7d68fe30e063fba030c06100fa155c7fd8f49200a019c7db407d9fc23d047f58fab00cf01fc44f400d800e09ac05d4009800e09ac006800900fa06b403380bba10202ca033c1ad04d6013403382af02e21ee40668b9d017501f6135807d1bb602f4004826b000e03968b180bba1022cca03ec009000e09ac01e80b280cb019426c9100809f138c8c4403f8baa327201ec77902c10026135803f1bb6013407e803f04d603946f48ddb08ce00247818ef5009e3c1a004c26b007e37a4673800d009a03943dc861f055e036c6ed846908aa119c00381c100123bec77c8efd1d1a3bb477b8f011f6201141ee8533080621a4431886704c2430444286ab01763b8c01e86dd09e9002601f826b01ca37a422a846700123c3c0278f12801311540068469007e09ac157882901ca07046f48ce7009a) (q (ReplayFast.packedGroup 6 0x4314224826e8097132400f814908321024196877900960e3203fc77923460764892404b8ef2132430a875f0292106400f84090556001401e84df0efa01242d181c3090200cc65d90810992001401e84df0efa01242d1867908e61fbc3bc86150ebe052420c801f08120aac0e18481074200cc09085e3197606141cc801121a1012600284c9007a137c0e1801f02921064204832d07f2457c30a87790ebe19e403f845f089211ac6c58637232622ec15582ad13461ad43ce87a705de012401983a100960be40928b7d0a3a0ed48a2868d0f9632cc5a141c38d1a403203fc4c90292106400f8409065a42f400f84c90292106420486150ef21d7c155803302e2070c26481490832007c20482ab000a00f426f85e3006605c40c0863f088a01fc26486150ebe052420c8409003e00cc1d0817102c905262648005007a137c30a87790efa19e42d781490b4611d4026c04d218a0024469866e829313240a483358cf218542d78779003e01d40048d8b086a14020a4c4c90cf2185431080050ef2052433784a9067e06ea0a4c03d0cf211bc26486150c421b4c2d7801f086a0aac0a488fd0f3a1d7c00284df0a5e132433c86150b5e1884369801f007a11bc21a82ab029245ec1568005070e0cd40de44df8c2a1de400f86790876362c1558007064a18a42b74007800e16ba26dc4450c51114e3af801f0cf218843ce87a70a710cd60dd825706b509be4698e48807b19e426481e7000a457c01e87a30369079e26f84e31c9106d666c90750a3500f630a87790cf2156c7248d8b09c60ab437940058cf2001401e851505bd00f60da84c90d9619e4002885f0f7e145489582c1210222ec14780b1022a00f4321838a807b420436582c111760a3c0588115007906d60f3867909921b2c0028515036a09bc3df912b01b2114c42f8643003e100c47e884483cf132436580050f7e145433c885f03e20d640da826f0c6e13b426d8335218a44ac32181e689b71b2c33c885f0a2a006420c90e50db211bc2ce81ea84df19e436587bf225106d61ac86cb0cf2217c00f8403198a35043bc90f1036a23f486c800b071903ce292857d10c903962b98bf28163007c33c80f2800b132405880050d96007c33c82c1210222ec147867b01ca03ce19283890c41039608a838a800b1324365875f003e19e400286eb01ca10548dd91770e9a1d1c3a084db1ca103963be826f01e6168c05886610dd6132413780b10cf2039420c86810bc618d415f8f8881e71dec33c84c9003e100c05886cb01e6196a137c005030f1f046784005800a132420a80b101c900160c380b10efa13243658679000a032428286f904de168c2ab87c108621bd2137c6790a0a032421b85570ef61b2c3e082df0f5a1c7447e88d703d613a4348847b0ab209ba37cc505019219e4264801f08061b2c3be85f70c6e1b6420c84090e82431435385a308e61f0437acd4f0e391a9e0bd838e800b061c058877d0992001435383590dd643dc37a8e1712a61df42d1866102b623f40bf823512621a145a48a108deb02c437584c90cf21a443a08d9b08321a041c546eb89921b2c33c86370e8242c4058801f0806196a36fc2af1bd245ca137c75f003e19e41378711064a11ba36cc6cb003e19e42fb90b106491a9e26483590ef6061c00f869102fa097c10246918cf2007c201838e8c93186415780128bab16348f141878162132407284150efa132400286cb0f821d7c2ea873f030d175605886790992039420c83351bde1a0400f840307190cd600f916302e20e22072c679003e100c36586210e82186432d40b18992007c3658d4121e21024072834d0efa132400280e52316175433586cb1a823e1405840e589920394365866b0f820d64327864881cb19e426486150d0e1b2c6a0877d000a007c201835911f21a4436591b305be0d5486480e5066a0c7a348c6cb1a8210648788779053203ce079838c837f04dc0df46878ef21bac156866e88d711240048d8a884305c41c880090387120465d81c2875b2bac57041b58d96350420c866b21e219e400f840306b2385c324829902ea03cc892407f875a11e403f8486800b135430b87410cf2256c00f8403000a091c8408115071d00160da84d50e8219e4209850b12b6007c201838f08421a1c23a846b05420012343c6910b451086365801f0cf2042c21086868d23135430b87410e8e1d343af817b0abe1c4482f41b589aa185c3a087470e9a19e4209850b12b6007c3af81b508ea00242698710836b135433c895b003e458c2c684d50c32185c285915f082605c40da803320be014c347c8bd09791a1e08a815700ae1a1a345d0f7063d1a1e00f86790bee18dc20f83888cb70e341578de906a2196a340c6cb01e637a48d982988cfb0a3c0a4467b9bd2338c32d46758c3204ea333c667183215dc53246678af215cc53946658b862b62304c00908e117be1e181310bfd0d0620383408a33254c1c540e58f82138c38a851901ca0f5a2aad0a70715114e28a867904b619d4229860909de1552264c4c90cce132433285ef0f8220da33ac25b12e5199626486650ccf1f0470b86668aa30e642a8466da2b23162334c4370aad199e45d908109fa0f54453877b0e4a0e2a332c68b0cc70e645d146618d0a077232dc7c103761c7a11ec59504b608f2229c7c1003e0b1422980dc8c97) (ReplayFast.packedGroup 6 0x1fce62c85c115e51fbe368859d22be104c32f8509032622f4887846c8fdb170c59845bf956616fc55c46918d222e1a3f2d0fb06de04ea149c2931a8e32d482d840908320cda3eac19923d210748c747d1917a11b21b7c36f05d20eca3e4c32501691f163e28a028b631a7c4ad445b8b8229e221ec69f198905ae75780ae82a705ac0a943078c2a16c20b5c16b087a103c1a6413f82a204fc1c440359a560c1c01a4153930a054c22d816a8e8b1d1457e449d9a4212740b346eb8b8a1baa3e2c5c11469140e3668502889f0cf4227473d8e7a1f22133c6b704cd19be34a8ca88a831a7c33742598d2a096226fc3bd09bd117e2a0845e847b1f0c11e41ef8c3a07ba07dc6a101f5132630b84c88f67149c3d942a5854a0a7a370c7570e6d04d6370813484eb1d8c13a47bb86c22542321c33d0c85129e2df84a68d0b199c619464d8d7e1932133c68504cd100e34f840286e341941b8434d869a15ba3d8c5c116ed1eb63d683bf11411eb656383bd15411e663cc83c5077a2b3a3cccb2b077e2aaa3c0cae504222bb23bbc7770ae615e45234777948a15dc5e14745800a2b6c1138ae48e53295c2e38a128e331c6448045ab8db616aa390c6d71a0d1c6e57b85c718011c6620b840709ae08bc6e747158b7636b42a1854b0a4e135a389cb8d07762f22388c84d23cd04263d3879d0ea632ec084401980460062383c1470ba20852380c22f05f51bfe37f8acb078a2c9a37fc3bd077e2a9a00cc01916e60ef458e46f98df22b441de8aac8df30efc1e28b2c8deb0c5c4af457b8a4617642bd45698afe15a2375c5c3140d044e3e1825b02251b6645a8c1b0af229d2297c52f15360ef45584665971215cc5c94607984a171457a40558c0e015433246818d022b942e18ada8d0317142e38bec89d313a4340404f9952013c12c46918ae62e42347cc290b8a2be2346cbf70d76315a345c1c7022a0712340cbef0b8e2b9a33ec4e30de519ee2bf8ca08cdf10548834661882e015c2a545f38b3215142cc85f30275196e6438c550e263cb21e5c50b12b6104c26a885d172a185c1e54633a216308a314c3251955181e02a8ae28c03180455483bf165118061e283bd159917be1cc8b1a8b5b2e1c2e18b788adf416c1c2814f066d156e19b81f50701156682d838105da253a29ccbcf0aee292a297c3c5077e2c2a12cc77704b112862508c228a3716fc62d45138b8e295219ac68b063905260a483348a0b03d418f41f78ec207da281c5cf0a2513e626b838089ef17142f743659b862e7a08ec11d06ca0f1456044e98b8a170c56e437b87860dea26fc3c507822ac20c5c18b0729136e59f85bd1695132620691ec830b339c0c244a98c12362a24dccbb02b111ae2b88470824304841c7445390961582210c7fd0d8221aa1f8c05300ae086a1c3c4f7170d0e0e3a7838e85bb0b7464886bb18190d961b983c102390d1654a86bd14510cd658c83bd078a2dbc0118abc85bb1adc3608c0a83cf2ffc2e18c2482930f041dd83c31652008c55440a7a16e30a203fd1d31851012e5bf856108fa2e7a00cc3c1077604740118b2c800b132433c801900fe05240028933082a164448082f9014e1d442938861001225641c840058992001400c807f0292079c30a801f0cf20cd43ce804b06c2274429382dd08a616b219ad1150991079e2e4801f0ca21054480814b0ea20e1c11741498b922cdc264407f800a01fc19a80190936052426488bb052e0a3c00f80b1005e19f203fc14906c2006400284c90cf21de40f383450f3a2744254807f06ca18cc1c184351ac90e0e15686151c92001c28186f286cb1d7c33c912707060fb482143458d1a132400281490cf236a430a86210812457c0f391b904fe1d5400f82d1073a0d345148a5909a228520f3c4c90ef205241b08019000a007c33c88bb051e0a5c210879d0f461e9c4e8838106ca0fc47248d8b0c520d1437981e70c0e06e430044218292132433c861511760a5c1478779003218842ce80b108d604e427c4149800a1a34342814900970014210804a89531de433c843b09be39246c585032311108600c849b099219e42108da889371e8c41b4453855601fe30a87790ebe01fc33744218032167400f84c91a82102402d832d0c2a1de43af867908a610bc3c0842088a7007c6a0840900b60cb41c382988893449c224845708a5117e08d90d888a736a43d387a3224e182c26d8606889336a43d387a3224e182c30284430c510e1e3bc833f85560e3219ac68d0d0a0cd20d6c1ad0ced0cd61ce8a9085f316bc2fb874d093507660ec838a85df1b4c217410ba3da0494085426f81ae03141ad41258e821d3c1c7811502fe035c32440198032001409241d98e4a0f520e1c32b0d1e11ba0c2c2af067a0c720a4c39917650496346868518f9013619e810506b5012e3468049873a05ba01ec0c701b6146a00cc005099219e43bc8615007a012420a85af009601342648005007a012402591150f3a19e430a84150b5e137c3bc875f08de10d400c866f00fe1d441b684528033132433c86150092105400f803d08de10d488a879d055616b400c800500961b4c26f812502fe08d444983d0824b132433c8615009210542d7801f007a11bc21a91150f3a0aac2d680190ef20594229404b882a19e419a859908e9012600284c90cf2052420c80490096))) (q (ReplayFast.packedGroup 6 0x13ae6f087db05ea00b4422416fa0da15e4275816e92af10842bc816f0d6e1b0452b44ed917603dc27682cd11ce0d1c002895689d722044a784ea92af23144c6805520da15e40b7833d929e03b207bc0f7082a24043a680b50b2217242a087c312ae119c1378ceb09ce0cf4688495781ee1ea620a89010e9a06ec2c444e9816a11748c940f781ee22ec16688e706aa0d1c00284e908a624dc323cabf0b3b13fc3e544e981ee1b4c81e855481ef1f0c45d800501ee16742c284e90d961a7c44a87a907f216ec09744e981ee16142ce82cd117600141a384e9131a1d9c49f84df139d0c0e34f8def21621d3c3a086df071903de16680f7117600144738303131a18f426f89368c7b1f0c1b4892b18de18f4016838b07aa08d442243038d961a7c6f781f10c8e0c0a4aac1bb2079254612d81188e6b1cd4057494f8db622024a4c147049e47642c04945847e32622c0c5d10b01114e1cc84528033006427f856107822d522e6c2550b9a3572340c0a709fe170a274c68109fe13a24a0c79106d2447c49f874119b524fe1b4892b0c7a0ed22f7c5ef1237137c84e430382b63e847bb8e851dba0c0c48d493d8b1217dc49dc8a3002522a611a838a8a5f0e741cc8a1889bf14bc26f83c3115124de836909d073a1baa13ec36b04f924c66f08013232524be1b582ae920f0e6481a406d8a4a160c3bd817700d91ea63af86370e8e1ea247fc495015d23ee011807291ef458c31b48f184aa35c2472cde1071916b61cc85ac91bf41b42bc8399146d231e12788388f0b379c1924555925636146738554861b1dec8ce8ca4828b0e64186412fa0da349c476888d1b8614ec097814486e31b4c3c88370883f1a54224440f883210241054371918e23a446b840f083e082c1748370832f43c40cb878480e72c9403948d78ba202d409f8db089c71b4c30c8389013e46921b2c415113d0b7e1b28b8c832f1a7c8d982df09c6065a039c07316290c3646b8b1d0d922dfa185c30b061913b62b884ec89df001484e44eda1e21b2c3e085150d3e0d64895871d0dee145427684ef0aae096c89a46af88c211740e3868b0d5d237658983c51571235e36086c31619234e4568aba918b23042bc88c507860f0455048c5961e0f1455a48c191820f0c1e08a00918328641e28a02916f2a941e08aba915b0f1445648b58ac20f0c8ba8560915b0f0c58a48a190ca02a406382f48bcb17942318d60913f1a54893430b85860c2a372c8e715a9015602a84e904ce1a02049c13d06c21d8c14581f507d6024c6224345868a1adc372489b8656131213bc2770712033415748958d3e441a197c2a1065d224e2e3885091231a24584402b804e00aa2bbc57716b1217e365869f10bd2226285846c83d70a840f5831e910f160c65043f387e636aa442c68918e109ee44d88c90f12221413d46f580a61bd2442c3a7203d220e5f3868917bd22063aa88dc80d701ac82d828b066d21ee86f8c2690eb06dc8f34629851e18a22bbca230aee2d1a314c3890c5105165368a5f028a283228cc51916761b045b34825988e15dc54143fb98560fec602480b991a1ae481741ff8b8207fa2b5c8251829146636486c3182912260198331022a15aa0aac1550912135a037c78311da2234458890b102e3144605806f185d0ed628c83b48907120c3b944bb8ed61da4626405d80ba12ea384c70909e6202a3e8c7d1097515ce5e28573179d153e366850b0822153a436c4390bd921ae20384d690cf2a5c36d8a988df31be45b386bf16bd080627691288157080405580c52125212e460909110951efe61b87bf17951c16847870488df19f42374865a3d60c72431c96d1a4a2552429c6c712911c6611787188fc31f8436086c5151521463ab8e8a909f0a04236484d876631bc1e8402197f20082425c6dd18f51f663ec89e490872884236447381ba090c21c8472906713ec802449b845e126a304c43507da18243394827985a2474633482587f630e2406c90b102e2a3a37cc6c30d8e323a32dd0d32011180e1e283bd140915be38d880d09fe454a212c56f05160a442ad41118222109456941a98352273a278c4f101b9178640686f9139d12966ce82bd0cb5094630185e104a1119e06d80c906b510fe25289071d950fa621f84f0824b185409241a98f32242c37f419588ce06a40ca8df080b3016404583e9066d207e67183d28f5b18544e8879d0c4113e625f8199045d130e1c283d0866f0cdc27c43d98b9e130a15cc7bd07b104ce0998d911bfa0ae47b741339f0604cc7b445fb8bf62142071c0e321750b3e16782b7057a3852167ce07059e3e0a372ca950d86289a05fca67151229ec05f8a568af70efc2bd4159805e00740ac46a98f5a1cda1c2c0c701ae097a16ac3bf14350afe18886e4821f043c40f82bf0709043e16a82bd021e3e443548f8690430af47c843859bf6381202cc05900b60e1226ec4dd07ed207e70c8e130d52388a40ec74f0c36187427c47bf85b62d123d8cc490bb2317a2c9d05b0702015c81d451b8a362ffa038c5c90a96164c3df85150d2601c44718e448b7f16fc2e387b0901f203c55c85bd1569203e2e285c11709202e45888c91ac6469c5f84809928a17044e6480195fe074463347fd984e171457b45c3984e170c60046e191de1b823fbc089010a0c82290c089010a1482197c32f08e9) (q (ReplayFast.packedGroup 6 0x5261a584d0827f148c25340a981524692099cce70d4a3aa207ec6db01f9012e2b0892b05b20eac0258904823b16644a441098a4a1dec0bb87590c820e3c080c433065903e64a588530ac9019e37188f901f2019a07bc725134a181207ac76b0ed2271205ac71b15b60d245e040ab99f2269a054c05111410136498886480331d043a7838d070605c413b4015917602a400a8615113e1a54169903d2326006401187a70f461e7420484150ef218543af8cf111960e84196845f021202ac8a240198ef21a548788255089100560548015082a0064369837111ae00a404291a48033005420a80a9169e19542a088bb009a33ac233826f003216bc05a8099002a15040268467015210541378ceb003216bc05a88bb000a060c1cc8cbe816b2d3c2f685e4809b02a40cf8015082a2d3c32a88bb009a02661cc84a2809b005420a80a9169e1d9c0cf8541117600140c1878311d6403c180851b04ce1ec43b840198e9a04fc72840158152013436980f5016a02641aa8347003222ec0028755023a00540ee807f0dba41b422985790e1629445258a79150609ec46c4015809a02641aa80a90da603d408e80b5068e22ec0028d2711da23cc44687d7127a0fe400a80f70ece273c080853b1b260ddc2b084ff172d005604c804d0da6001445d80a9003202d407a893d081210641fc83551a4e23b4446811d069e1d7c3bd8495015e41b429a851d20b20c84042832d002a0e3207ac75f11fe2d8a05ac01902910266054804d0da60c7445d84930646027c3be819f032e339c00c82a10dda02642d1807d0265026607a86d301321d7c3bd816f016a18dc2048c8b088e1164196839502fa02bc05d875305ce158c278416f8ef61d3c8ca84e281eb0ba4105840f0c2e02d2026c019015222ec002877d009a0c0c635811d00fa060a026c0f5068e006405488bb000a1df4181898d009a008c08e81830e6606c40b7404d84de1dec2fe8517009a18f42e68239031503d6054819f003222ec002877d01ea168c03e81c7023a060a0e3c6cb0f821a7c85886df1f723e2c1588f7681eb02a40cf80191176001407a811d11be060a0d8c3bd07820e745164183931a1d5469388fb22e1047605385c304ce079a07ac6cb0f821a7c6f788950e4e0f5c22b8443205a42d200cc0a918d60c0c45d83a90306006480683990ac2099c332401980321b4c05483a9127a33c447480f503061d9c002878311da23cc44687d7000a0d1c054830318d61a043b387a5049e22ec1fc80f7139e040429d8129042a08e475541018e0a1c2c38940f78f2a108416e8d930d1a1c5c35b8bf481eb1b4c4958d8505d2339c0f0840f002604742174019860602a463588bb000a0062061c35b10ed0066011898d0752060c1a38767003240342b980f1077a16b419e4019931a1a0400c89ce815303dc06184150a82227c054857105f206c407a8101023a09bc3d187e707a903d60618415015215c407a41b1882a0be444f80f5023a1e8c3d386510a8645a40b2411d92761622054c005117604740618415113e150407b877d1a4e23b405483470ade06c436981010bed06c64a085ee8153030c20a889f0292030c2a0841501ee22ec3af81b10da60c8c18e80b50e9a1d1c3a09059018e0e1405483d70f4a36c20d8c755120e13b208ec0c3082a227c2a080f7117600143be859905f203d41a38555020215bc3c541018da624ec05a40f5847e06ec62185428187030c81e87a30d2a18548c990f107aa04040dd40c381ee030c08e81dd0efa01f456a88bb000a0c0c03f81b10292255c07a834702de099c55f40f583760f441c290550646124c18e80f504d21f6c65241b18efa01fc56a9199118a1ccc1a5816e823b03dc18180c30ae22b5445d8005023a0d1c0e38183075a40342b983bf067a403421086c101c9060e69a908b1bb5047618180f701862b5445d800503760f4420f8257075a403408e8323063a23e46738644823b466407883c506960cf2061c0f715aa22ec06186150d2a40f48c986b50466137c27740c3830603dc45d80050606114c49b811d01860d1c2ce814986d224ac6738e670ef60ed2061c005117603dc0c1830301861b4c3af8323063a339c1e9838b047e0f443cd80f5046a372208ec56107862bda061cd2711da232456a898d0bde24dc495811d116a0b640618148830706c40c1861521e2227c34a903d09d211140dd88b3089e119c3794183836203dc56a8303117600140c185550f160d3c32484e883070f440dd81b311ee458c0c141b181ee2b5445d80050362185434a903d0ef2464c35a911f123506c607b830315aa22ec002875503620d1c0e387670f0623b422986470f111e2e4c6891a838f41944958ce70b2e004c1c58171038e0ba43e441c78676119c63789eb1a46006c0af81c6836303dc1818ad5117600143aa83d10376095c0d887670f0623b42768323066a23e46f0864489db263426f8788883f34d40bb908b1026458c157836d0b12033419241b187a224ac673838b036204ca181c6cb0f820c0a11dc23b06b503de07b85710f86107c20a85c90a8224043a1874d0ea202d4276846704de33ac3c584e689db1ea420fc4ed12aa185434a91930ef243c420f81018202113c1ad495592aa13b616688e70f8613b43698353069e15541ea824d09d60c8443288f90036256e2c481850025) (ReplayFast.packedGroup 6 0x46c4417822b0666032482a806521ee073203dc4e1073a334c3878824802309fc050861f0efa1a943bc82f7000a396c04c8d2711da01ec2d1906d13ee17c418086d5045a0dec0f685d3014a19744688219090209244a9801107ae22ac1c5831f055a13aa05ac39d145d01ee30f877d0d4a1de468d80a1046202d403d882b00ae139419f829e80f710442e786d5013202e42a4845108c618d43a6875106521314051807a816b1d84050861f0efa1a943bc8d1b000a026469388ed116208c472d827f0246189c30680b509ca17441c682ab001218d42f1829f090e19841f887530076059205ac27f0142187c3be86a50ef2001404c81230ece242c483872b045a2afa050c61f0efa1a9427a80b51176187c3be80b508a60e4436a81810d4a1de417b83af05be07b42e980a502da0884207865d0fee0cec1eb824f0142071434581751136106c0e38405064d0b7e3bc84cb000a0dec1c383af05be1f1c84e42df875e1afc31187670f0623b4446839905bd0e4636a86a50ef2166443c85cf01fe104484491a10ea210743f2821504e60b9c892839111362564195809d083e0372229c0b50096114c03c4455810e02240429179064101e60259083000a0ebc69388ed111a0e6403c44538b32115a05ac61f0efa1a9405a81e5a10204e409484b5210609fc3bc800515de079410e835f8d721afc62b87cd18690876577818b0ece349c48588ed1162223431387810e5a14dc1af40b5816a060430f877d0d4a1de417b8e5b0462346c22983af094607b4052824f081e197446880a107ae120422a821d053d128e30f8e5b04fe1de400281e506f70e1c1d786d50c3e128c1bd438787320e1a251c399175912561cc8ba888a7346c11886a50ef2166443c908902761d4419f40b588a602d48418489875e420c22fc27f000a1d9c15fc90b01d902d630f8c070c3e1df4352827f08a6060c3bc90810272079415f80050eae1d9c693890b0e8a23b405a85f106bd0afe56a8005031715cc1d683bf01a621ea0c1c005030624ac15f83af0732062c5d441838c3e048c1d783990306349a229c59908a6115e2c0824f0b4a1184103870688a7187c25a8d1b0efa1a9472d877903ca114a171c7a306320f4a0f2cd8505c60792229c61f0efa1a9425a89070b3209fc002845305560ab46d78009053e016c23684f301da19343e580d288a7114c688864088a7187c3be86a5096a08c43bc8500889f0cb419f444982ae1eca1c8c0d702ea1f6c1c8437b8e560dec55f437d81ae036437b4377889610cc414427786ea223445888170c4e46b439683c306ee14dc571416f8c3e09dc0b7431b81120c6a1a0c34106f9111e11785f28887450c5c3443d980e01ba04dc50d013510be39b916d10a110a669388f30fbe23b445887670c1e205c36e90be8843349c1ca86db11da23cc3d187d70e11107e352843908d9106e2e982398472085a207c45d08c634aa1ebcce119790f2639f8b6a8143050c05043af87321a42118c031218d01e65c88b8700f22de2101ccb71ad1038e3c687f90f1e20143fd8789121a07440cd81ff075e16e410182310792038a1e2c399101d0eae15b8772872b452c27f437b8ece349c4e788f3043e1f2a0b4c7570d8e0a2480d40bd8a12172c20881690b22240405e860b1306421425e43718f86405c480435f86be0efc5e3435f8eae1ff442d8c34869323741e188dd07822a8a181c30316420f145624303877a0efc54f40718b2201c2075c0eb1b5505ce1fc8886827f05cc242412d8bb204fa07ec12d1a4d012e07e80151176012c33140fd860603f40258399000a22ec3e38ba912560b642b083ab0db623241f988d905862272181c8bb01fa012c70b839911a503f602588bb0602012c45d890706060e641a487550f0e1f4c3c488d9000a2ea407e856086930e6445d804b000a241c00a8e17067b03bc069856081fb184407e8840860722ec35c80ec86030e645bc42f982460014483875507322ea45d287670dba1cdc16ec60f1032206c85f881685a70e6483741238732048a158c1770eb214942198641089609f669a908b055d09ee1cc8ba484ef0e6c3f0425585121caa0c5c0051a4e23cc0dd821f0ac1048e0b78254818b165442a84848097239c1cc88bb018a00542ee80050f861d540b7839d147e28bc50185c70ac216ac46487890096062a07cca010b8e2872062ce171176005406280f9127e137a07cc0050bba03e406282770b921f0c28a81230b22238c12e827d073209ea13ec5910d26145434c886d0aad09ee1ce8a19147628bc50182850c1e224a13bc205022a24da102c3990a65031600280f30bba03e40628115873a2302062c75520da24dc2bc85710dd61cdc40c8515022a1a6421d855701820314064825d040904561cc8a3b1cc22862079c5910b921f0c3bd848501e612e45e9840702ae00b401381150912112c2ef84e684d32c441e28ab684ab2ebc3608b7a8467144c50841e186be0782112c41b09f1085630e827c83f71b2c21e40ff8a4e07ea07dc0fb01fd042e20d810a82f30db40bc417382e61d620ebc6bf03ad013e34a804e841b1a5425441e78aea08920f0c5c506f5071e044820c83630dac21441358eda04d2007d0a5001d03e607c86c50d8e20d20cbd0db0ce21d34211855308ba39420c5ca03077e28b20c1d0350f8e1b820b7c6c5100d))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc05088df0246174c04940a183760194249801100ea028403bc5d10ef21f3c21d857f02a2108c33982ab068101960208e17000a019402488df038d01960dd8041002201d4249800501420194025832301460a841ab81270c3601dc1ff41278a4a1d846e384490741019630f8e5b046220ac03240a180821d9c70b8049000a02643c1816111e501d60208e17000a01d41a38049008e1da405088df0f0623cc3eb86dd113902860208075008e183c70b8049068e049c00286dd113a236446d88b111de189469383f9169e026203ac1bb000a01d4093816d0022385c020831b02461d84023804902de0c74191809f05420d5c050877b0a4a10a413c85710681049e0208e17000a012402386bf024e237c21441279c2e010402480750096011c002888b01431b7404c80838c6a243a03ac0411c2e01d413f80050c3e01241188d1b008e080c2b8809911be1dec29285d10a7e08aa03ac0411c2e01d203cc52d024d01de0bd83dc80eb09fc002861f009220ac02382030ae202643bd88df00b71d845e98ca10a4a1e7c02d886e808f0e741cc8a3a8083239c02384f500ee01d40238083075e093c00881ed0ef2060417b800500f2088405288d1008206bc1c783690e7901067b08f771d0a01048a88fcc80f301e4041c24f08aa160404f83a9062608543804077808e13d430f804700ea122412787610b02051c383809f062e0c543dc8dbb093e24ac88b86f080eb011c27a80471c2e01d403b82df009501de03a80471c2e128c0c14075808e004470b859900ea012c36a88790b9e03fc3fb814b0276087c0f7821505ce19f203ac0470b32004430f82311a3601d40fb87a507aa1e7c2cc876104960d9c21c8077207e11c420b853d048901de153816522c60e8203acd1b0b3208fc0fb40478c3e011c0bb858d00ee020c463807506ee09f2041c04b0daa07a203bcd1b0141011e70b8077092a0ea41a38047000a1d9c1d7878311e61f5c44e86dd04f501de0238e1700ee0d1c24a80050ece0ebc3c188f30fae1afc44e86dd0ece0ebc3c188ed11de08da03bc07700961b5470b877d0c3e04cc18e4077808e0ebc22f40478562004403b826d008e012c12785810b4a051c17d8eab0e0e0c4c29481750105011e1a9859910f2422420880ff10c2011c0b2426d8b32124c1d4804b0daa173c208840b01fe0c744308273035901de0088e170c3e08c468d826d00ee0c4418b892b0b021f1c17c40778022187c1188d1b04da0ea403b426d8b32173c208840b10c209ac0d640778c3e08c42cc801100ee21846608417111d01de30f807500ee0a7c13681bb066908de3ab86070e6e09dc5d2422b865a120a10fc411088e11d415581ac83ef1de41188661089e0a920d6c4bf035a152a0f4c8131a6a0dac0c2406d97ba160c03682371a6a002441c405989a600ca008c77d0c3e00440f4821f0ec60d8445d828b03ee1dec6358291045612142b48059071a02bc329830c852331ac45d828b05221a94680871902b107de10f80110f8642040f483610efa187c0fb877918d608ac2e48591028203dc1c7422b8ef20d84113c593071d087e00887c3043e089c11586cf1a020d5456b824d0492141c2ef86e921de0fa2115c21f00221f0c30f858504561b542e585091932238c2ef852104930d9c1e9422b843e004430f8585000a07a4113843b0092086463587c3009609fc11885e70e2211b4279864d01d9089e3be861f03ed087e70b81e900221f0c0028049043208141ca80ec84331afc3e180ed18d618442d588b11b56189413f83f906e2012a0fbce170d4907a64738010832f15fc292836120b6015c3b1833710d60fbc219862d00c2431442140a182ee08c415383dc8023385c050801102d70e7449340118c3e1df435280a10022065c84088bb05220a2c0e6876308760cc405f8159081e04f401a806114420fba05fc8bb05160a448408331039a09fc002861f0ece056409e827502d615c4485839d017d05ae198816b07dd056645d828b2102056415d41cd88761de42bf85250ad205042b6862d02fa288486285e908da101c82641978142065c46f8049000a071e69388f3038e048e46f8122832f065c3be861f0d4a004421d8779111615fc2928569009615b45a7817d08c2073406785e8839b2d3c20384170ef215fc29287610aa60e84170847a832f02843be80110c3e001413f8767032e237c15f41979a3608c472d86a508761de4445857f0a4a15a42b6817d00ca20ac02b8b4f053e11641dc82ab0bd245340cb40658cf61f3c20b879f065a07da008c011117602840328048838f1b540b0c21f01d9048e8368767044e0c02049c42101d9019604c8635000a349c475900f16ae03b2008c0a10c3e1df4352877900221d8c1b0829105164204032807d0b46048c09e838d0ca6002424087530a3a05842e9803501261b5422c91a082c304a4002877d00fa349c476888d16fa14dc1ae412386c21d8c3bc85930f76449408d8653001212043a940658022420414583610efa1d8c050861f0d4a1de43da838d055a19646d786530012178c03286d50b9e10448d084d702aa0bfc231848d090e11fc26287b10e062e54220406586c20a4414590810f6a1de40a0838d0bc608b40f48065019605fc0b0406586c200243b1863f09ae21ac11783db05fe0fdc682917f091a3d14243847907ca) (ReplayFast.packedGroup 6 0x1dec49f413394822b0c0f38b98824f2e3c2578bca8247178c08d411d86da465208dd0d31db5044e63a8910820b1bb4419403b80760e3a07fc5e321a6400a07ecc6b01e503de3b785d90b7a4092075c28901d503be4708b7507862b4a072c0e5163e0ef45ba40e587820eec59740e38a3e13da064c6dd1a0501763f68b3e8083178c32d40118b9e01741ec40038c3e000c00880290112005c013808501820334020829d01ca038c45d8d1502ba0324687804b117e344c0008ebb06b6161a071c0030022187c00b8029053a22ec07140e5873a2452071c0c90022000c00b8041004e021c3ab852f1b0a343c36381571a3a03441cd893912d225c42bd896e81a3247c49089190af6244a020c011002e00a4001861f053a0104064c0030022187c00b8029053a22ec1cc8974817f0e644b740419a1e0102050c347012d01d64c489cb0af6250a008c0750f860044001861f01420d8484088bb05da229c064857118d615642e480b9017d0326001861f01420d8403a8011019231ac2ac40c98c3e000c0088075014222ec160829d04e2229c17687c30e2242041b085c90b22120466d80bf81ee0e2a04ac3690129028603a8011000600141ce8c6b0a5e2304142809301a603b2049c3990f8901d6001801100ea1b1c35c839d144d01d603a861f000600443be80a1012601f405cc77b09f9024e001801100ea0b0445d827f0c3e37cc49580a10efe4204094815301260e740028757014a2144396872f141e248c4928a4b01c629e2052c60305aa2802049c0750006054c008839d0125028603a88bb0c3e000c453827f0022001469388ed000a22c440b8361073a0e343bc8a8080db0a2403689e300fd024e22d8a0e80eb0b4c008c8e70006187c00888bb114e098c8408129096a001403a86b90d8e03c44ec80fd169901d600880030c3e22ec4538263096a0b046f9892b21062bbc13f8005031609fc002861f0ece242c3fe81a880cb03945f440118006187c03a801105360106089804a802300440018092802301d400883870006187c0028041075e123c26f839906790106001804100ea00441c38003000a427403288d28023000c00880938d8e01061cc8b148023187c001804100ea0a6c02580930ae2102c07f85cf10f2422420881651a2205d40d5895905560aa41e8832b00221f446de886081330a2403f40938006010403a80051a4e024484e84df06920da41cc809504d102461cc915c80eb31ac03a407b820a0374283835a80eb000c03a861f0aa101d61278003000a187c03a857100f60ebc0bb848f0382050c03b839901de02445d2860f00e62142048c177039e0244155867680ff1d5c217407b828e02e44a44075800601d41cc8b15000a000c03b909d07320ef40118b6c80ef0e642214075800601be411811c80db1b1c59e40658d8e0f0412a4041911641ec002813f00da012a008c0c90a1a213a001c005002201043b190811176015c0018065004e030403790c506ae343c3dd82e30d390196001804111760044002806f00ca1b543e181a50e220d5a032c06f00ca000c020801100ea31ac0ac407586c201d43bc8c6b044d01d68408e1700ea001445d827f0c3e1d9c21e4075800a22ec3e1871106ae09fc1b0877d0ec6187c36c8c6b03ae1eec2c986850396046c89280d108d501be473800280b71de41ff84350c12016c89840658006010401ac8bb0516420402b8718800701940b5804100ca22ec145908100ae0d843b18011000a1df40378075000604f42ad85d3006a0294202850d11aa43141fa905d06ae11c47c985a280070104032807502b2019403a804106c2164c0088e17000a000c3be85a300fa1bb4425900680eb01bc02080111c2e019445d828b04fe420402b83610ec6001430f87b5066e222c03b8075073a1f8a037c0410022385c03288bb051609fc840805706c21d8c002861f00f61d9c049813d0ab6301c037877b017e01fc4858c81073a080c547407f83ba120c03f406f84fe00143be807d0b4601bc6e8877907fe1822049c0050082019403d87670022385c45d827f2102015c30f87bb0922072c603815915aa1df430f807d0b46242c3a289cf065e3d2c0fc8e8480f701040088e1700ca22ec145827f2102015c1b08763000a187c3da8337032e01dc603807480ef1de417f805b071901d63b3807b0f0623b4458839d101901960208e172102053484188bb04fe329c03a81e519c6165c03240758082420445d8ca71c2e0534841827f093e0196094800515de0d7c0948005199e361410e405b80120d5a020c05b18d6016c3e1804102460f4a020c04100ca004470b804900b61f0c002861f00ea0d4c1a7852101da0e541ea8571040a09341b382430cd101d6166805a80cb010402d80051c2e0864024405b80ca0104049805b1c2e01040328049068e01d400280770f3a1e8c36a80ed013236b436d86110d7e227444088d91162232467986ad06ea25ac23e8970813317443b086bf000a0e542d58571013222c42a98bd30a4a358c6e3815107f2360a03bc61f0a42016c050801100ee01d202dc0650082016c049c8df1c2e01241a380050125048e36a83190095016e70b804100ca012403a861f0142016c445804a80b70d1c3bc80051056016c2b880928143385c020806500920d1c0028099012713fc07640658082385c00280650092)) (q (ReplayFast.packedGroup 6 0x1a9407f40d580861ed4089807d0b4622ec13f82c10006187c0a78df30ef224ac3528bdb1f420ef41d183e281a71ed402f40c5a1021ed409488bb04fe2144069872d0bfe30da03fc11300860d84001861f00fe1a0c3bc82270c3e1a0c3bc88910cf2420416083610282132c08b888511060744062838d0bc6434c1558d33045e09d2062c81d2102065c21d84ce80ff010c089800300fe03540b180c481ab010c84082c100fe12446c2809e814302845ed40c58c3e0d842ac908100d204a445d827f10a21cb40ac806900fa17fc615407f8226010c84088bb000601fc14581970376027c8b08098813f044c001809f01430efc57d409f8226000c5ed4099917609fc09f407f8086044c45d827f05820d84001861f03aa37cc37c892b02224584428860f071a1de463f40438226000c30f8043010e005c01380851302346c1cb8287126a36144cb807f1a1e096c4a680df0252057c257823d0ace211c4eb80c50bae22640e885c1076e271a03fc1130086000c4f24071847611a2021c07111ce010a036c951018a08f2021c113014201c4021806d0d12061c0018113190901b604680030226010c03f8e1700d901fe001811301de010c5ac8bdb19060b4416d916102d101b63448c848087044c0018bab00861f040388cf100d901be1278ad700dd01b602180710226000c70b8757050e03ac5ac8afb00fe01b4495915b05b20354602407f8d8e2bec0348c2b02620262036cb590d8e03ac143807f102201b203fcb5915f62f6c3638757189615ec630406d80fe412c09481728087000c0898bab00da03940f682f700e2060408980030c3e093c04f879106d2123c49583d50bc60ba41d490d30f421e9418883130436050c10582871ee63dec7a98e6f0d4a088c3f5877900860fb47ba409f8226000c04f81638d7e321204fc07100da039404f81130006017c038806d01ca027c001811300e2058c1dd8bda82c7000c089824f050e412c03f812911a20fea04fc24f0b021c1c04f82fb045e0dbc2ed911681cb03940018113050e058c1e18afa82c701a409fc0d319050396001811300e2047c8b080e4823f187c40540e58226000c14380e5078603bc584892b05b205fc58340e58eae034c03f8851209604a439683f9160e023444390d317b6066c630406d80da044c050c003175501b603680710226028409f800302260a1c30f86f90302039402f91ad03da1d5c3ae885120960bc43078c8511b220b41a585110e1a0c3c43e883d0fd2047c16b40e58226000c5ac40a180da000c08980eb00d2039449582d9014103ae6df916a81430a1c30f86f901421d5c03f875d20ae0bc428840a1814201fa072c069050e187c37c875701ca01fc069875d05e2028482b851120421efa050cb4502622aba036c003022601b45d5409793924582036c07100da24ac04685810f2e0ea2046c4cd0aa901b6038806f0006044c07282870c3e1be4038875716b202342cc916110b201b442890d30b9e1cb460280a1012e2f9a050c34b09a22bea04bcb09033631c2046c0e5050e187c37c916110a2183c63f40718226000c0b180eb0382023470b82cb05a22c7c363813b0ac23cbc5ba8611061220fc41d88190fa62f9435983f908ee01c43d5901c811b058c70b81c10006044c07581630f821d5c58f81470d8e0a140468b8f012e24ac16c8c6b07a62b0c1a385c52035025e0018113163e0a1430f829b16ea15847978097068e0adc0cf815b02563aec31c8eb8811b000c08980eb163e0a140e0894116ea02340508560811b044c00180eb158607042e48b1f0d8e051c0b185611e5e18448e688af11721f4c3ff86b3061611dc046808f17021b342878503098103ae0b18113000607040758e17072e0a1c33f82d114562a4c3bc911f152e293c184883f109220642578be507f201c4635812a81d7058c70b81c10226000c1cb8287145604ec54b80eb149e0286050819e81d728ac09d80eb149d058e08981c118d61f0c001816b17761afc30f88cf0ac205b45da87790b562b0c3ab8ba10996058c5ba416b8226000c0d48397050e1a240b58c6b142e0f0c50b8a9701a6170453e41c781de04ca0b5c003022605aa0e0c1130006062a0ddc369045a24ac3bc8ce7076906a65dd83971531062e5d5816b872e2a1a089ced90f7a32c40b580cd019600a48c182af022505ae3ba836302d5060e0c18a5f072e2e120c1c183072e2ad45b4857b1705060e5228a090af629720b7c16f210105fe36d83f282d73b640b5416d8d7e05b20b5c02d02d6420445d828b02df0d843ba87bd1b1a32c434d810682db1a243b686dd05ba236c38582c3075505ae3ba90270f7a36348c1867902d62ea45d2876d0d7e1b740b681d682d71ef48c18775204e05ac143839703ae2a020b6c2dd05861cea0b5ca85072e2ea20b0cb3f0b8a2a920aec38d19be0e3c06b817e829f0d8445d9081029e07541c641538ea20dac1b6853f0a8a0d040ab415187ce041e1c7838d020e076a016d07f0b423634351899120fe162c01687bd0c9e094c0a8402d805a26443ba838520aa1f9c691826f071e0e2c34b892e805b0ae41c2907f1b1a1ef434d8cb1005900ee0be838a805b1dd401682af1152044a016c02d06d600ea0a8c7bd07a6044c2338d388297130c15741479b7e31ac8b58ac2827f000c2d340eb952e03ac50b413ba23e) (q (ReplayFast.packedGroup 6 0x1be3b389cf07321b2405a406d80be04543b380030bba00140fd820501da273a007c003000217740218169001d010e0008043009623f429780490d861d9c00185dd000a1d54008808d09be017c4e7857100da01c4023806f08761c8445940718ece273c2b887550f12243436e80c92132220427985d7068e2512036c571009608142e489330cc2055a02fc5bf0736024a021c0110b96000c00085dd0ebe1b441d884df0a5e01243618767000a1d5402f8043078a1e244e7890d0ae214248af8c9908ca011a02fc0110b96000c00085dd0ebe1b441d884df0a5e0124361800500be08141e2909c80bf1f0c05e404f81f208cc3948343093a290a016c4fb01ed00060088c6b0022017c000802d04b6013c34a80dd092e01c2027c25b00d900b6000805f002200b42c2806f0a2a013a037c25905561a5421d875f16ba439426c8324805b00043bc805f005a43c48ab88fd0806421c192402d80020044037814700be02042e489330b22054c1b2917b2179000600887c3106e00443e1805f00e601e436580010b0a1a7c28a835904a1000600880fd02b601bc09580ff00be09740b483df005a00041cb912f170101e600887c307aa01bc0a1801100e603f4095904f00be090412e8079005a02341cb8ac316ea07fc5d040798b961b442c285090cbe104c0c98c99227a177c00e84b680ef0db403c407380221f0c1ea805f00de00440a3807301021b2c3e1824d04ba003c42f835100ee01ec2fc869f0aae08040f84081825603fc0a1808114822a645358a1705060d2c2e2814e81030e5c0998b8e80e701cc6f2801080ef1b2c3af8735115501ce008805f049a1054499890103b60592037c1890021017e00887c30006062441b80ea808715f4073402d810228aa011d04f0f1a1fd43c788030256049c39881c68023004401680030cc60b4c2c6812d084e0052008c02d00be00440218077005a017c0088043075e00140018663001e008c8cc909c80871f040378599016e0a6c02586cd0a16104443c854f0b9e443c8b2888908ea1f4432b87228023017c01680ad092a004402183af070e039413d915f0b59010e32a8090802300b424a8011075e00141cc8b151722349c361909d00e602545cd4011805a1254056805f000a1d54008865502b20514046827b00e61e2446c839900862c52056c02d012f000c331405f85a600b604b802d0006017c0af8c7903161a7c36581770b1a109c47b408194b6056c09580ad0102285a0b4c6cb0d3e1f0428584130b62215c10484370795053e1e0875b0f1e406c40182d9095e24ac527412d88261b443bd81770b1a0e0c21385888023166432a84150da216dc43c85cf22be19848bd8011035a12c43e84097812e00b40a78169001e03740b586d7180a31fc6418c4b0c2604b463040dd86b21a7c33590f122ae185447e8687064a0374155859680431e24486802082d71b2c34f87c10e3e1c741a886430b2e166a007c6cb0d3e1d7c3e0850b22be104c2d884d510ba1c74377874d0e8e1d04007837d05d6070a05bc6cb0d3e46ec05b91770ce905a6016800318f1025e0af805f829e00b404b805e82c70a0c0f0415f805a2eac5ac8c850eb60f04141834b0d86406c3c782d90ffe24ac5ed8309190505668af86950c2a1de420a86550b320d9488a9063041a1e8c3d38751087219440da917b08ea1ebc892414f805a062a0a1c1a90d8603fa09fc1a114ed008e03988ad004622da076c52f0d7a03b2029c0532279046e095815b023504ee64a8b670b52325c09d84fb0c2633ec5f3411f872e2e02089c6c30f1223648da86db190503fe58f8397145503ae5d88397151903960028d27149a00143c986dd0e160d1c1d440df8d4218ea021c34b0fe100e65d1839714fd000e30f80030226010c01c8029002e22ec14e89fd13ca09fc00f8dab1162236435c87c31a0227fc36d8d5480ff25641c5403980fe239c01c407f807231ac03f87790072010c1b082c1217a0aac38c822681ab1d8c1b087530582126c840407f8072010c03f80d38ef60d8445d87c3013f207c1c6407f8072010c45d908100b71f0c02040398086187c45d8039013201fc02d40999c2e229a03fc3610725016e01c80430c3e192c02180390f82420445d8041903e076201cc0430226000c3ab861f0072420c25a8ca7023e010444886830ef2132c44290d31842066c44140418006010c01c9083022601043bc84cb013e12d484180690131010608980030c3e1a9437684fb008100e60219081058222ec1b081130ec6000c30f807f027a047c02d86790d060f8406290eb087644c444282ab00120ab405d8305234600e2062d08107c21de43da88bb06c21d8c2d1807d071a053c00484250902182202dc043210201fc09e8003022607b416088bb06c21d8c1b9805b0a9a1dec0698099018a18fc1f0843b01aa0bdc1458425066202ec874879b11ca193c38883e50492425423c837f098e10b41d383c710e5035602d80430c3e02e2062c77b0086420409e87b5117609fc1b081130ec6000c30f86a5018a0a2c21286ed09f637741f58d771fb631142b58483181d0316021861f09f9016e021908100fe04f43da8113058222ec1b087630006187c2d1807d01a6031406a842501be1de402d838d0bc6434c32c8009200a386c433819103463c847af823503b5037e3da807d0b46) (ReplayFast.packedGroup 6 0x1a5401e82ee8023002c01c8019000200c4008403d826e05c47554011a1921b4c1d486430f0a0042018c00b0072000400c803108c202541278cf1075202d43d28ddb062e01fc10d403b8e0a1572018c679006200040058039049e2b5c00c8655209e1b4c67883a90f4a0d1c01d81bf038a011405a803d08260c941d788cd175639b402482071b0a2f6c27d8c131aa5012673682170642072416c82e9182629245ed404586220c5c4958238807b006400080b50826005437684fb1c3e0b247bc403b8da6117405a88a3062e0e2c0d7821a807301e4018c06f0033000c02f803880231b4c310861700b1003667383b28017000470b800100221b4c00c800d0032002c27a801100321854005805100021b4c3af815b207a350414a801b881200c200cc01900161dec00080110da600ec00d828d06d62194673838c80770064005877b00a2000400886d3016e00ec01e8177023219dc04085d5049100f6008800b00021b4c00c80b70ef6399c01d862b00a2011414a803d03d6431406384ea807b000400886d30032002c05b803b0ef6399c031862b00a2011400086ed00160044315804700a200f4024831707a10126028815b0016010c3bd8e670076078c030403d82b6012401e4063870a1f9c17a8072808f011c27d4061894a280c1cc8a1680930e74095404780921b74023404582b61b4c05b8015025613ec3768ebf05663b0201ecded03463ada00cc00b00a200443af800122be104c04a80d7003205dc2c68813003b040403040198da6104c8af809501ae00bc2c4875f02b600c429586b10866122c046803d0032018400e83ee80331b4c209915f012a035c017862108c60b1c00c403d862e02740a583d10076097a018c32d006602ec79d8076805f185c054401d82fa17a200cc0a30da602cc01d804300660e2420680192142157c1c5401989160922006c28d2079002e02880110016426c05e86150ef2000436986951a8206c417783f9010605c41c7400b8002004436980190812185c2c4803d00160c441e8400b8016000400886d3003200c402280b70b2e00bc49581e300a21bf42048617007a162400e80b107b6037c05e904f000634441e88367062e1bb4218809707ee46c40068767075e1e0c476849506021b043e38788801b178c27d8091001900f60008019002210243698031008a02dc00582570c2e018c0468589062243dc1ed80df0302014417b8003071606cc81f86ed05ea036c01e85e3012e20bc07083af09f60394048cfd9200212ac74440638b2e01cc1c58d1106ce06cc81f843109ba11b2022c00100221b4c00c84090c2e162431080510dfa002c02280eb02ea0f541e887a5069e0c5c44d40458932000400886d30032102430b85890c4200bc018801d0162014437e83db0016037c0c08003049602b40228311062a0e2c11f81b3207e13142f180e509e61d9c1d780dc808b004400086d300a2002c0c080df003200c4017801d07b6102437e86170c42162412580ad0716014400180010016004406f801907b6102437e84990da6185c2c4824b030200c4017801d0c4202b449581e3001a0ebc3b385e3016206cc81f80dd01ce13cc3d2846d08620242006c5e30dda13ec869800d1fb23b847a88fa51f1e0114086806304ca1002056c499016202f40018ce7055e0024451892b01b608fc2f580e50ece0ebc07384630dda02b424a40e78fa213cc06e40e58dda13ec8698fbd1fb2388407487dc80330144005801101be02f4000801901ce039202cc6d30c4217dc3a0829500b103ae44b81bc81cf037c82786d300360a348648095002a219433c86af05d21b8c07784fb18260c8c3c4834711b21c2c64240e58da602dc1c5817100660c9406bc295016902de67382af018e0d3c19a401980020044209809500a2002c06f80bd209e1b4c05a8295065a00cc00c81710c420e3c1c586790eca207c6738cdf19c637a400487a51256035c06d83d1050217ac05b846d09e603741d788cd190613ec07786b71a050376064878311e61f5c13d83990ac2059c24a40c9a1a6041205bc17107160a8c33c80df0ae2118c0dc818d08ee02dc24a8c84816f02f405b40ad8f8e02b484e40bd870e01a205bc7c7015a273c63f8135190502d604a86d312b502ce40f8184815b1adc37d8af70ac204c461340a38da6006c14a80a32349020e03e85a30bc6046c002812e80170044037805100fa002c0028049008e1b74041406f8d423632028c001002201bc39c8415011a0254028810903fa02a2028c0950da60a5402891a481531dec19686a70065024e0bd804308960aba040c3cf0716339c039406f800200448df8001011a01bc0088081082a02540494097a1a60e6405940958da618641468588812710543ea86d3012617cc2a387a5008202a2049c74d20d208ba048c24b049102062cc806e80f7105464d8543024a35cc43f406f80de01e6169818a80e7141419a406f81f600460088e17000100e63318c788023000c00880390cc6163c63c406d8bba03aa008c09700be3cd4001808d0021017e001907f0b4200e2021c77b023900466278b0117be202c2bd8c68801f04843a9400b80fa056c2d1812b0245000600088e7002100060088c6b000600042ee80430022003c02581150a5e001402f806d00de15c4079869f0a2a217c1ac815b0016155c01d84370589)))) (q (q (ReplayFast.packedGroup 6 0x205400984db109646d462f4013923a084461e9109187d004600680010016420c45d8361210204f40ae8765000a1ed43ba800f0f0623ac80788ed111a04a40018c6b002631ca006c0010016420c45d8361210204f40ae8775000600341498c6b18f10036005800121061ed445d8361210204f40ae8775001e00343e0881f0c9e2112007cc6b00f90036000800b21061ed484088bb00ae0d8409e815d0e7e1dd4006828f002200cc00780b10f461bb427d881f10ea193c00d819f0dea23c200dc5a31f1a0af470f400f917600348418361210204f40ae8775001e1e8c317881f10ea1bb427d88211c45003e84188bb06c2420409e815d0eea1cfc3da876316c6168c0074011834e168c03e800f8bc60322006d08311760d84840813d02ba1dd402b800303aa004463c400b801e0074018803d0002006c0108767000a1d54016800f003a002c147827f02520a4c01186e511ce003401b900d00ca03c40a483ac801b0d840064037931a42743c188f30fae23b4464888d11de1d5401b85e10c020c0c3cc859f0a75008e3b38005052600cc4c680550046199c3bb86d900fa1b9c1de8070807b0084002802d001e000400e800b052e0a3c00d8293029a1c6420a80330ece2634021857109c214e42bb88250e2a00f2021c98d0f06178401188ed11e623243eb839d009d0036006884d03560e2a010c0210083003c00e80318f820102010c02d003600c4000800b003a003c147829306c20084088800d00860e2a010c05b05261464452802080871c9442640318002002c149801b001e05340198111006100ce1b0800d076900c6000800b003a0a3c007801b005a0a5c38c9153028218a414985190043178c86986ed004100b60078001003a002c14b812900360a4c0168031006604e43f78629000a2bbc0468039119a15cc078887b0d8600f61a583bd129d00e657787670eaa1e0c47688ef111a00dc1088537123a30f45e68267187d00de72a86a880671b4414b829306c2054409284910e7e13543b38005034a361403e878311e6008c3eb87930d1e212c8da8160806300b4005800f0002007414b801b052600c409c87ef0c5201a42f190d3011a044437685a9004313ec6ec80208063104c368829706c2054409284910e7e135431086790da20a4c0d28d850b4601f403480a10dda13ec6e9813b02262d62016c00b08261b440078001003a0a5c1478293029a089408585cf08c61314029916507a1008e1ce8345014a273a00ec8bb0001006e0058001001e1dd407d836101be0542007d0810001002e00588e70002002c25a8ed9210204a4001800f1c2e1a0c63c84bb0c661e0c47688eb201e31cc4468633002719b484c8826801f000c76c87f3210212d445d82c1114e37cc49580130dfe1a0c63c84bb0c6624b44e7400b8002420445d805b0002420409488bb0006003c145816f001601f42d1801b01322b5c1aa81b7059d006e34184a118f200643e6839d14e100661ce8a62801700040078e170006000445d9081001e06ec145816f06c2041c39f806b00322ff434186a500360074603800a803b31e425985e3022e19b47a789091ec607cc1d28aca80370e1439282af071500661ed828b10d614c424c81550b9e15c40c785e3022e1bb434186a518f219b47eb90091e9e24241fe82e504520ce44348261079a20040e8906b15f9003e1b080030ab2365400740138f820762007cc79073a29fa005c68318f212cc84e40018016239c005800100060624007806d0ebe1b4c63580f302b6004c864803d1a82185420c801a802700040058003031201b43af86d3001e16143e186950032025405980430026162414a87110066011429584330f3e0fbc2fa846c8033000c005818900da1a7c34a800f18d603cc0ad80010da618c420c84610826012c432812b19ce011c3768ded1d820ad475f400f801631ac00080030016062403686d303761f0c00c90c9036200743bc8d4122be40f41928711001e019c1c682ad1bc20c7c1a9847301b205e2007c0010006002c0c4806d21921b4c6a083250c2a1de40d8875f088a22cc6c582ad0f860f4c1ea800f06a609344d680ae803b000400c80030016062403690c90da61f0c059801d0026188200ec00100161f0c001818900da006486486d30166385c00e875f03760fe420c8413006200e403380450b761c4413f815b03760bdc1c589530dda011c016820501de304c01140318da6013200cc00b0006062403680010da600740dd8695003202d4000800b00060624036875f0da6007434a869f0f8606ec00c809501661c4402285cb0f3e01240ad82f707a60e2c1ea831712a609342fd86ed08da011c45e802d040a00c4095843e805b3b7c70f8f4d1d0e067401b40198d3e1a5482786310826012c00c81a9006204fc07781030aea1b040168a7c80930624001806d0d2a1b4c3af87c308ba02540598039807201163e1890307921d2c1c640398f8617e41ea401d8b92164403d4019a09e0fe4318804b035200c461081df01de1b04659818280231f0c1ea824d1089002e0008019002200e400584f50079002e008803902ee1dec00080190da61d7c005858d0706011404a858910260a5400e40458b1a1184463403da1921b4c01e85f70c420a54017403d8832102404983248063047c52d401180020064369800b0072093c00886151a82) (q (ReplayFast.packedGroup 5 0x34ec487909113bd004e2d989fe8023007c4f280f50f8e273a007c0850332160400489e50eaa01d405f400b800a01bc003c001000625dc1cc8ed913d9001600080050ebe033c0668027000e185484d800b06c2420434a800f21d60c1c37987bb0d961f044a3400f80020014003909b0016351c8af88630d2a0d844e880c1002e43140438d85003e033c06680cb004e35bc0078d0f0f7616440ca89350eaa0342007c00100560014000909b0016351c06680cb01821ed488a918b04be030a003c0070002033c01380cb018203346b68361108900360458089021e27f2003c001000e002e005839d0732245a005c935072e2602004ccf901561aec4fd400780de00160018001125200a4002816f073a27b2002c003000224a41cb89768003000400280070012329c005879d22be00446a0400b80020d84002877b001222ec1c0805700161e44003863f0a9a10ec23c80b9051623941f2800d0f3604f432781f5212a0f6c1bf842b10e2465c3558378801b0004002800706c20e0445d805701720a2c00685931949003601a81cc8013001c00280010012185401288ba801300240008007000a0d8445d876316820a2c15d4009800202e400240078002001400480068017427c862400991760d843bd879b013d001e0008007000a22ec160828f005e0092003c0050ef600041b088bb2102329c069838d19ce207c671826b114e0f443d1814b041e0c7a002c00b0ef2000445d82c12102002409c80051c2e18a427e400580020b040059081001204e41ff88bb0ef200141478695064a091c21a8d8b11660ab433e8006800b00048408009096a420c094800b2306000c4738c79094218cc0028c2311ea30ec29b400980020b0445d800b06c242f400480990c520d6433581788013002c0008361210242f415588bb00120ab4006813d03ea10d40078695064a11bc459400f80161de40008361210242f43b1800d07c2460c3da800f11760024094800318d6168c06285b5090219e43a9851d18f21edc00c400d801600041b09081217a0aac3bc800d024a1a548af80d50e921eb4008cc8b015d0036000800b0ef20d84113800111760d8400590bd0556002416087790006207438c80d50bc619b4243400b80820004005908311760d84840813d02ba003400287750eca1d0439f87430252015c3da800f0f0623cc3eb8011069a0a4c147803300260bcc4c68c6b00360174053884b2369006e4c6878311da22344e785a3003608441ce8a6e80371bb438290111f460e8c1ce8a44802704f4192878311d6403c47987d711da232444681290ba6132436881a70136168c86287d1089a0fdc23b803b123a) (ReplayFast.packedGroup 3 0x13b484e84930f962afc1a384fe801f26044e3894d0026038c4dc400d8002021c6c2800f000d002e0028001019e033406580c11ada34d40008005000e021c6c28085002e0224014800b1a0212b414c800d1a1e344c00a89a9132e26044fe894d12ce023c16d82831cd500360038001019e032c06080cd1ada005c0148d010532150425680871b0a1bdc0088ced1bde093c17e874107061a7c00a8959001900463ec88c3003e02f4008909d073233da008c9971302271c4a689b902c6259a005c00511ce000400280070ebe021c6c280850016003c008801999da093c10b91790f4a251a008c01f0fb202f40088013017e))) (q (ReplayFast.packedGroup 2 0x33d401c87d9138e26e4034811103a5002600f89c1136227b440487cc800f0014003800b0012000400680cf019a1bcc337400980020014003800b001a239c004400d802e00a468082128013001400380010ebe02140438019000a001c005909b000200343ec904f010e361400f80bd001e349c476915f0012) (q (ReplayFast.packedGroup 1 0x1425a8ed9210600041b08003001200ac4e8400b800e42040948005096a3b6484180011062000c65380091a8e002c3e086cb073e00fa005c7d9003e) (ReplayFast.packedGroup 0 0x10006022c0574003800a239c0038005194e002c00390810252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36953 : (runProg 6 (evenMask 217) (s36953,get4 s36953 0) p36953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h63 h64 h84 h91 h94 h95 h96 h100 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36953 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,Z7847,(R u1 Z4 1)⟩,⟨Z676,Z4734,Z676,Z676⟩,⟨(R Z1735 u36 36),(R (R Z5734 u48 48) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2501,Z6806,Z2501,Z2501⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z868 20),(R Z4884 u48 48),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1888,(R (R Z5847 u48 48) u117 117),Z1888,Z1888⟩,⟨Z2671,Z7030,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z368 71),Z3876,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1081,Z5045,Z1081,Z1081⟩,⟨(R u100 Z2057 100),Z6172,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2885,Z7247,Z2885,Z2885⟩⟩,⟨⟨Z546,Z4308,Z546,Z546⟩,⟨(R (R Z1337 u92 92) u94 94),Z5371,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2271,Z6476,Z2271,Z2271⟩,⟨(R u28 Z3091 28),Z7577,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z710 7),Z4775,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,(R Z5766 u109 109),Z1763,Z1763⟩,⟨Z2576,Z6882,Z2576,Z2576⟩⟩,⟨⟨Z291,Z3739,Z291,Z291⟩,⟨(R Z916 u84 84),Z4927,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1928,Z5926,Z1928,Z1928⟩,⟨(R u100 Z2706 100),Z7063,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4020 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1127 u94 94),Z5224,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),Z6244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2927,Z7287,Z2927,Z2927⟩⟩,⟨⟨(R u28 Z562 28),Z4532,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1447,(R Z5395 u109 109),Z1447,Z1447⟩,⟨(R u100 Z2288 100),(R Z6584 u95 95),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3200 126),Z7683,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,Z4797,Z758,Z758⟩,⟨Z1817,(R Z5793 u109 109),Z1817,Z1817⟩,⟨Z2619,Z6899,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z318 71),Z3789,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z980 20),Z4949,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1974,Z6020,Z1974,Z1974⟩,⟨(R u62 Z2786 62),Z7106,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z476,(R Z4092 u109 109),Z476,Z476⟩,⟨(R u71 Z1167 71),(R Z5273 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,Z6324,Z2171,Z2171⟩,⟨(R u121 Z2955 121),Z7379,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4600,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1518 62),(R Z5538 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2358 62),Z6664,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7777 u95 95),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,(R Z4861 u48 48),Z811,Z811⟩,⟨(R u100 Z1860 100),(R (R Z5821 u48 48) u109 109),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2652,Z6934,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),Z3833,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1046,(R Z5014 u48 48),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z6086,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2836 63),Z7171,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z492,Z4236,Z492,Z492⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5305,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2226,Z6404,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7484,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z631,(R Z4664 u48 48),Z631,Z631⟩,⟨(R u1 Z1672 1),(R Z5577 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6715,Z2434,Z2434⟩,⟨Z3355,Z7823,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,Z7852,(R u1 Z12 1)⟩,⟨Z682,Z4741,Z682,Z682⟩,⟨(R u100 Z1741 100),Z5740,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2505,Z6816,Z2505,Z2505⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3694,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z882,(R Z4890 u117 117),Z882,Z882⟩,⟨Z1897,Z5855,Z1897,Z1897⟩,⟨(R u20 Z2679 20),Z7035,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z387,Z3880,Z387,Z387⟩,⟨Z1098,Z5054,Z1098,Z1098⟩,⟨(R u100 Z2067 100),Z6188,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2899 u64 64),Z7266,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z550,(R Z4396 u48 48),Z550,Z550⟩,⟨(R u91 Z1387 91),Z5377,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2275,Z6492,Z2275,Z2275⟩,⟨(R Z3119 u92 92),Z7627,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z719 7),Z4781,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1788 u36 36),(R Z5771 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2585,Z6886,Z2585,Z2585⟩⟩,⟨⟨Z295,Z3756,Z295,Z295⟩,⟨(R u91 Z954 91),Z4932,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1936,Z5964,Z1936,Z1936⟩,⟨Z2735,Z7069,Z2735,Z2735⟩⟩,⟨⟨Z440,Z4028,Z440,Z440⟩,⟨(R u7 Z1135 7),Z5230,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6264,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2935 57),Z7292,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4548,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1458,(R Z5400 u48 48),Z1458,Z1458⟩,⟨Z2304,(R Z6600 u95 95),Z2304,Z2304⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7704 u95 95),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z787 96),(R Z4818 u109 109),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1848 100),(R Z5799 u48 48),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2630,Z6912,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z322 71),Z3803,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z4972 u48 48),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1981 7),Z6032,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2792 62),(R Z7140 u95 95),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z480,(R Z4108 u117 117),Z480,Z480⟩,⟨(R u20 Z1189 20),Z5283,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2187,Z6340,Z2187,Z2187⟩,⟨(R u121 Z2959 121),Z7392,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z599,(R (R Z4622 u48 48) u109 109),Z599,Z599⟩,⟨(R u63 Z1568 63),Z5548,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2386 126),Z6680,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,(R Z7788 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3639,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z830 1),Z4865,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1864 100),(R Z5826 u109 109),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2658,Z6944,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),Z3854,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1054,Z5019,Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z6108,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,Z7187,Z2857,Z2857⟩⟩,⟨⟨Z515,Z4260,Z515,Z515⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5330,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2236,Z6424,Z2236,Z2236⟩,⟨(R u57 Z3020 57),Z7497,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4680 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1692 65),(R Z5710 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6733,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3375,Z7828,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z691,Z4746,Z691,Z691⟩,⟨(R u100 Z1749 100),(R Z5747 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),Z6823,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z268,Z3713,Z268,Z268⟩,⟨Z907,Z4895,Z907,Z907⟩,⟨(R Z1920 u117 117),(R Z5863 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2693,Z7049,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z404 1),Z3885,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1103,Z5199,Z1103,Z1103⟩,⟨Z2071,Z6212,Z2071,Z2071⟩,⟨Z2911,Z7276,Z2911,Z2911⟩⟩,⟨⟨(R u28 Z554 28),(R Z4406 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5383 u48 48),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R u100 Z2279 100),Z6516,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7632,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z725 7),Z4789,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1792 100),Z5780,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2602,Z6890,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z304 7),Z3776,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z971 20),Z4938,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1951,Z5984,Z1951,Z1951⟩,⟨(R Z2743 u61 61),Z7077,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z459,(R Z4036 u117 117),Z459,Z459⟩,⟨(R u7 Z1143 7),(R Z5261 u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6280,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7300,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z577,Z4568,Z577,Z577⟩,⟨(R Z1472 u61 61),Z5406,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2316 u61 61),Z6632,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 Z3231 63),Z7717,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z797,(R Z4852 u48 48),Z797,Z797⟩,⟨(R u100 Z1852 100),(R Z5807 u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2640,Z6919,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z327 71),Z3809,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R u20 Z988 20) 28),Z4976,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u7 Z1990 7),Z6048,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2815 126),Z7158,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,Z4200,Z484,Z484⟩,⟨(R u96 Z1217 96),(R Z5292 u48 48),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2194,Z6356,Z2194,Z2194⟩,⟨(R u121 Z2963 121),Z7396,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z609,(R Z4631 u109 109),Z609,Z609⟩,⟨(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96),(R (R Z5559 u48 48) u109 109),(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96)⟩,⟨(R u126 Z2393 126),Z6696,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3326,(R Z7795 u95 95),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3647,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u65 Z847 65),Z4870,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1868 100),(R Z5835 u109 109),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2662,Z6976,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z344 7),Z3861,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1073 u117 117),(R (R Z5032 u109 109) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2024,Z6128,Z2024,Z2024⟩,⟨(R Z2874 u117 117),Z7236,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4284 u109 109),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 Z1280 121),(R Z5336 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6440,Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z7520,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,(R Z4696 u117 117),Z654,Z654⟩,⟨(R u65 Z1700 65),Z5715,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z6762,Z2485,Z2485⟩,⟨Z3384,Z7832,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z703 u94 94),Z4768,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1754 100),Z5756,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2542 121),Z6872,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z287,Z3733,Z287,Z287⟩,⟨(R Z911 u84 84),Z4901,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1924,Z5878,Z1924,Z1924⟩,⟨(R u100 Z2698 100),Z7055,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u65 Z421 65),Z3996,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1115,Z5203,Z1115,Z1115⟩,⟨(R u100 Z2075 100),Z6228,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2922,Z7283,Z2922,Z2922⟩⟩,⟨⟨(R u28 Z558 28),Z4516,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5388,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u100 Z2283 100),Z6532,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7672,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z742 71),Z4793,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1797 100),Z5786,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2610,Z6895,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z309 7),Z3783,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z976 20),(R Z4944 u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨(R u62 Z2777 62),Z7082,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z469,Z4060,Z469,Z469⟩,⟨(R u7 Z1149 7),Z5265,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z6300,Z2161,Z2161⟩,⟨(R u121 Z2951 121),Z7308,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z585,Z4584,Z585,Z585⟩,⟨(R Z1498 u94 94),(R Z5413 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2321 u61 61),Z6648,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3301 126),Z7728,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3609,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z802,Z4856,Z802,Z802⟩,⟨(R u100 Z1856 100),(R (R Z5817 u48 48) u109 109),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2646,Z6926,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),Z3827,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1023,Z5007,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z6068 u95 95),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z7166,Z2826,Z2826⟩⟩,⟨⟨Z488,(R Z4224 u109 109),Z488,Z488⟩,⟨(R u96 Z1228 96),(R Z5296 u48 48),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2219,Z6384,Z2219,Z2219⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7472,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z621,(R Z4654 u48 48),Z621,Z621⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5564 u109 109),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u63 Z2413 63),Z6705,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3341,Z7816,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3663,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u65 Z854 65),(R (R Z4876 u48 48) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R Z5841 u48 48),Z1873,Z1873⟩,⟨Z2666,Z7015,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z3868,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1077,(R Z5039 u48 48),Z1077,Z1077⟩,⟨(R Z2053 u36 36),Z6152,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2878,Z7241,Z2878,Z2878⟩⟩,⟨⟨(R u91 Z531 91),Z4295,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u28 Z1302 28),(R Z5366 u48 48),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2258,(R Z6460 u95 95),Z2258,Z2258⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7563,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z660,Z4704,Z660,Z660⟩,⟨Z1712,(R (R Z5725 u48 48) u109 109),Z1712,Z1712⟩,⟨Z2493,Z6794,Z2493,Z2493⟩,⟨Z3390,Z7841,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,Z7849,(R u1 Z5 1)⟩,⟨Z677,Z4735,Z677,Z677⟩,⟨(R Z1736 u36 36),(R Z5735 u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2502,Z6807,Z2502,Z2502⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3690,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z875 20),(R (R Z4885 u48 48) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1893,(R (R Z5848 u48 48) u117 117),Z1893,Z1893⟩,⟨(R u20 Z2673 20),Z7031,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z369 71),Z3877,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1082,(R Z5047 u117 117),Z1082,Z1082⟩,⟨(R u100 Z2061 100),Z6176,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2888,(R Z7260 u95 95),Z2888,Z2888⟩⟩,⟨⟨Z547,Z4380,Z547,Z547⟩,⟨(R Z1339 u94 94),Z5373,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2272,Z6480,Z2272,Z2272⟩,⟨(R Z3092 u64 64),Z7584,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z713 7),(R Z4777 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R Z5768 u48 48),Z1765,Z1765⟩,⟨Z2579,Z6883,Z2579,Z2579⟩⟩,⟨⟨Z292,Z3752,Z292,Z292⟩,⟨Z917,(R Z4929 u109 109),Z917,Z917⟩,⟨Z1929,Z5934,Z1929,Z1929⟩,⟨(R u100 Z2709 100),Z7064,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4021 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1128 u94 94),Z5225,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2928,Z7288,Z2928,Z2928⟩⟩,⟨⟨(R u28 Z563 28),Z4535,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1449,(R Z5397 u48 48),Z1449,Z1449⟩,⟨Z2291,(R Z6588 u95 95),Z2291,Z2291⟩,⟨(R u126 Z3201 126),Z7684,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3534,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z779 u32 32),Z4815,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1845 100),(R Z5794 u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2620,Z6900,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),Z3797,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 (R u20 Z981 20) 28),Z4950,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1975,Z6024,Z1975,Z1975⟩,⟨(R u62 Z2787 62),Z7112,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z477,(R Z4096 u48 48),Z477,Z477⟩,⟨(R u71 Z1171 71),Z5274,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,Z6328,Z2183,Z2183⟩,⟨(R u121 Z2956 121),Z7381,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z596 u92 92),Z4603,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1519 62),Z5542,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2365 62),Z6668,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7780 u95 95),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3632,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z817 1),Z4862,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1861 100),(R Z5823 u109 109),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2655,Z6939,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),Z3835,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1047,Z5016,Z1047,Z1047⟩,⟨(R u71 Z2013 71),Z6092,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2839 63),Z7177,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z493,(R Z4240 u117 117),Z493,Z493⟩,⟨(R u121 Z1268 121),(R Z5307 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,Z6408,Z2228,Z2228⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7486,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z646,(R Z4666 u48 48),Z646,Z646⟩,⟨(R u1 Z1677 1),Z5578,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6716,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3359,Z7824,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3441,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z683,Z4742,Z683,Z683⟩,⟨Z1743,(R Z5743 u117 117),Z1743,Z1743⟩,⟨Z2506,Z6817,Z2506,Z2506⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3696,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z895,Z4891,Z895,Z895⟩,⟨Z1898,(R Z5857 u117 117),Z1898,Z1898⟩,⟨(R u20 Z2681 20),Z7036,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1100,Z5194,Z1100,Z1100⟩,⟨(R u100 Z2068 100),Z6192,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2900 u64 64),Z7267,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z551,Z4400,Z551,Z551⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),(R Z5378 u117 117),(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R (R u91 Z1388 91) u92 92) u95 95)⟩,⟨(R u100 Z2276 100),(R Z6500 u95 95),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3120 u92 92),Z7628,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z720 7),Z4782,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1789 u36 36),(R Z5772 u48 48),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2586,Z6887,Z2586,Z2586⟩⟩,⟨⟨Z296,Z3757,Z296,Z296⟩,⟨(R u91 Z958 91),(R Z4933 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1937,Z5968,Z1937,Z1937⟩,⟨Z2738,Z7070,Z2738,Z2738⟩⟩,⟨⟨Z452,Z4031,Z452,Z452⟩,⟨(R u7 Z1137 7),(R Z5231 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6268,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z7293,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z573,(R Z4560 u109 109),Z573,Z573⟩,⟨Z1461,(R Z5401 u48 48),Z1461,Z1461⟩,⟨Z2306,Z6608,Z2306,Z2306⟩,⟨(R u63 Z3228 63),Z7714,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z790 96),(R Z4819 u48 48),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1849 100),(R Z5800 u48 48),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2632,Z6915,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),Z3805,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 (R u20 Z985 20) 28),Z4973,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u7 Z1984 7),Z6036,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2809 126),Z7146,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z481,Z4112,Z481,Z481⟩,⟨(R u20 Z1195 20),(R (R Z5285 u48 48) u109 109),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2188,Z6344,Z2188,Z2188⟩,⟨(R u121 Z2960 121),Z7393,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z602,(R (R Z4624 u48 48) u109 109),Z602,Z602⟩,⟨(R u63 Z1569 63),Z5549,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2388 126),Z6684,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3321,(R Z7789 u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z840 65),Z4866,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1865 100),(R (R Z5828 u109 109) u117 117),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2659,Z6947,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z341 7),Z3858,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1060,(R Z5022 u48 48),Z1060,Z1060⟩,⟨(R u71 Z2021 71),Z6112,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2858,Z7200,Z2858,Z2858⟩⟩,⟨⟨(R Z517 u27 27),Z4272,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5332 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2238,Z6428,Z2238,Z2238⟩,⟨(R u57 Z3021 57),Z7499,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4684,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1694 65),Z5712,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u127 127),Z6744,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3376,Z7829,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3451,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z699 u94 94),(R Z4747 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1750 100),(R Z5748 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2518 57),Z6827,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z269,Z3715,Z269,Z269⟩,⟨Z908,Z4896,Z908,Z908⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5864 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2694,Z7051,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z405 1),Z3976,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1105,(R Z5200 u109 109),Z1105,Z1105⟩,⟨Z2072,Z6216,Z2072,Z2072⟩,⟨Z2913,Z7277,Z2913,Z2913⟩⟩,⟨⟨Z555,(R Z4408 u117 117),Z555,Z555⟩,⟨(R (R (R u91 Z1392 91) u92 92) u95 95),Z5385,(R (R (R u91 Z1392 91) u92 92) u95 95),(R (R (R u91 Z1392 91) u92 92) u95 95)⟩,⟨Z2280,Z6520,Z2280,Z2280⟩,⟨(R u62 Z3191 62),Z7639,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z733 71),Z4790,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1793 100),Z5781,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2605,(R Z6892 u95 95),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z305 7),Z3778,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 (R u20 Z972 20) 28),Z4941,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1952,Z5988,Z1952,Z1952⟩,⟨(R Z2744 u61 61),Z7078,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z461,Z4040,Z461,Z461⟩,⟨(R u7 Z1145 7),Z5262,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6284,Z2151,Z2151⟩,⟨(R (R u57 Z2948 57) u61 61),Z7301,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z579,Z4571,Z579,Z579⟩,⟨(R (R Z1495 u94 94) u95 95),Z5409,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2318 u61 61),Z6636,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7721,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3603,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z798 96),Z4853,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1853 100),Z5808,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2643,Z6920,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z328 71),Z3823,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z989 20),Z4977,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1992 7),Z6052,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z7161,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z485,Z4210,Z485,Z485⟩,⟨(R u96 Z1222 96),(R Z5293 u48 48),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2196,(R Z6368 u95 95),Z2196,Z2196⟩,⟨(R u121 Z2964 121),Z7408,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z615,(R (R Z4636 u109 109) u117 117),Z615,Z615⟩,⟨(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),(R Z5561 u109 109),(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96)⟩,⟨(R u126 Z2394 126),Z6697,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3328,Z7809,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3649,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z849 65),Z4871,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1869 100),(R Z5838 u48 48),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2663,Z6978,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z361 71),Z3862,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1074 u117 117),(R Z5036 u48 48),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2030,(R Z6136 u95 95),Z2030,Z2030⟩,⟨(R (R Z2875 u117 117) u127 127),Z7237,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z523,(R Z4286 u48 48),Z523,Z523⟩,⟨Z1288,Z5337,Z1288,Z1288⟩,⟨Z2245,Z6444,Z2245,Z2245⟩,⟨(R u121 Z3047 121),(R Z7536 u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z655,Z4699,Z655,Z655⟩,⟨(R u65 Z1703 65),(R Z5718 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,Z6764,Z2487,Z2487⟩,⟨Z3385,Z7835,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z704 u94 94),Z4770,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1755,Z5758,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6878,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z3735,Z288,Z288⟩,⟨(R Z912 u84 84),Z4921,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1925,Z5898,Z1925,Z1925⟩,⟨(R u100 Z2700 100),Z7056,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z422 65),Z4008,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1123 u94 94),(R Z5204 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2080,Z6232,Z2080,Z2080⟩,⟨Z2923,Z7284,Z2923,Z2923⟩⟩,⟨⟨Z559,(R Z4524 u109 109),Z559,Z559⟩,⟨(R u28 Z1410 28),(R (R Z5390 u48 48) u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2285 100),(R Z6572 u95 95),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3195 126),Z7674,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z746 71),Z4794,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1799 100),(R Z5790 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2611,Z6896,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z315 7),Z3784,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z977 20),(R Z4945 u48 48),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1971,Z6012,Z1971,Z1971⟩,⟨(R u62 Z2780 62),Z7083,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z470,Z4068,Z470,Z470⟩,⟨(R u71 Z1158 71),Z5266,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2162,Z6304,Z2162,Z2162⟩,⟨(R u121 Z2952 121),Z7309,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z590,(R Z4594 u48 48),Z590,Z590⟩,⟨(R u62 Z1507 62),Z5415,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2348,Z6652,Z2348,Z2348⟩,⟨(R u126 Z3302 126),Z7729,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3610,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z803 96),Z4857,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1857 100),(R (R Z5818 u48 48) u109 109),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2648,Z6928,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z332 71),Z3828,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,(R Z5008 u117 117),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z6076,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2827 63),Z7167,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z489,(R Z4228 u48 48),Z489,Z489⟩,⟨(R Z1231 u84 84),(R Z5299 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2220,Z6392,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7477,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z623,(R Z4655 u48 48),Z623,Z623⟩,⟨Z1659,(R Z5570 u48 48),Z1659,Z1659⟩,⟨(R u63 Z2415 63),Z6708,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3351,Z7817,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z194,Z3665,Z194,Z194⟩,⟨(R u65 Z856 65),(R (R Z4879 u109 109) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R (R Z5843 u48 48) u117 117),Z1876,Z1876⟩,⟨Z2667,Z7020,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z365 71),Z3873,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1078,(R Z5040 u48 48),Z1078,Z1078⟩,⟨(R Z2054 u48 48),Z6160,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2881,Z7243,Z2881,Z2881⟩⟩,⟨⟨(R u91 Z535 91),Z4296,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1313,Z5367,Z1313,Z1313⟩,⟨(R (R Z2267 u36 36) u48 48),Z6464,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7564,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z663,(R Z4712 u117 117),Z663,Z663⟩,⟨Z1729,(R Z5730 u109 109),Z1729,Z1729⟩,⟨Z2495,(R Z6797 u95 95),Z2495,Z2495⟩,⟨Z3412,Z7843,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,Z7850,(R u1 Z7 1)⟩,⟨Z679,Z4737,Z679,Z679⟩,⟨(R u100 Z1739 100),(R Z5736 u48 48),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2503,Z6812,Z2503,Z2503⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3691,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z877 20),(R Z4886 u48 48),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1894,(R Z5850 u48 48),Z1894,Z1894⟩,⟨(R u20 Z2675 20),Z7032,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z370 71),Z3878,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1087,Z5048,Z1087,Z1087⟩,⟨(R u100 Z2062 100),Z6180,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2894,(R Z7263 u95 95),Z2894,Z2894⟩⟩,⟨⟨Z548,(R Z4390 u109 109),Z548,Z548⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5374 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2273 100),Z6484,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3114,Z7586,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z714 7),Z4778,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,(R Z5769 u48 48),Z1779,Z1779⟩,⟨Z2581,Z6884,Z2581,Z2581⟩⟩,⟨⟨Z293,Z3753,Z293,Z293⟩,⟨(R u20 Z924 20),(R Z4930 u48 48),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1931,Z5942,Z1931,Z1931⟩,⟨(R Z2714 u84 84),Z7066,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4023 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,(R Z5228 u48 48),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z6252,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2929,Z7289,Z2929,Z2929⟩⟩,⟨⟨Z564,(R Z4540 u117 117),Z564,Z564⟩,⟨Z1450,(R Z5398 u48 48),Z1450,Z1450⟩,⟨Z2297,(R Z6592 u95 95),Z2297,Z2297⟩,⟨(R u126 Z3202 126),Z7686,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z780 u48 48),Z4816,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u100 Z1846 100),(R Z5796 u48 48),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2623,Z6909,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z320 71),Z3799,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z982 20),Z4968,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1976,Z6028,Z1976,Z1976⟩,⟨(R u62 Z2789 62),Z7123,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z478,Z4100,Z478,Z478⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z6332,Z2185,Z2185⟩,⟨(R u121 Z2957 121),Z7387,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z597 u92 92),Z4604,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1520 62),(R Z5544 u48 48),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2367 62),Z6672,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3317,(R Z7785 u95 95),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),Z4863,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1862 100),(R (R Z5824 u109 109) u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2656,Z6940,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z338 7),Z3837,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1049,(R Z5017 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2016 71),Z6100,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2842 63),Z7183,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z500,Z4244,Z500,Z500⟩,⟨(R u121 Z1270 121),(R Z5308 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2232,(R Z6416 u95 95),Z2232,Z2232⟩,⟨Z3018,Z7488,Z3018,Z3018⟩⟩,⟨⟨(R Z647 u109 109),(R Z4668 u48 48),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1678 1),(R Z5581 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2449 u109 109),Z6731,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3372,Z7825,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3443,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z685,(R Z4743 u109 109),Z685,Z685⟩,⟨Z1744,Z5744,Z1744,Z1744⟩,⟨Z2507,Z6818,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3708,Z247,Z247⟩,⟨Z897,Z4892,Z897,Z897⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5858 u117 117),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u20 Z2684 20),Z7042,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u1 Z392 1),Z3882,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1101,Z5197,Z1101,Z1101⟩,⟨(R u100 Z2069 100),(R Z6200 u95 95),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2904 u64 64),Z7271,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u28 Z552 28),Z4403,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u95 95),Z5379,(R (R (R u91 Z1389 91) u92 92) u95 95),(R (R (R u91 Z1389 91) u92 92) u95 95)⟩,⟨(R u100 Z2277 100),Z6508,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3121 u92 92),Z7629,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z722 7),Z4785,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u36 36),Z5776,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2596,Z6888,Z2596,Z2596⟩⟩,⟨⟨Z297,Z3763,Z297,Z297⟩,⟨(R u91 Z961 91),Z4934,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1948,Z5972,Z1948,Z1948⟩,⟨(R Z2740 u61 61),Z7075,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z453,(R Z4034 u117 117),Z453,Z453⟩,⟨(R u7 Z1139 7),Z5232,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z6272,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),Z7294,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z574,(R Z4562 u48 48),Z574,Z574⟩,⟨Z1464,(R Z5404 u117 117),Z1464,Z1464⟩,⟨Z2310,Z6620,Z2310,Z2310⟩,⟨(R u63 Z3229 63),Z7715,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z794 96),(R Z4822 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1850 100),Z5802,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2634,Z6916,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z325 71),Z3806,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z986 20),Z4974,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1986 7),Z6040,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2812 126),Z7147,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z482,Z4116,Z482,Z482⟩,⟨(R Z1206 u32 32),(R (R Z5288 u109 109) u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2189,Z6348,Z2189,Z2189⟩,⟨(R u121 Z2961 121),Z7394,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z605,(R Z4628 u109 109),Z605,Z605⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5551 u109 109),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u126 Z2390 126),Z6688,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3322,(R Z7792 u95 95),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z843 65),(R Z4868 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1866 100),(R Z5829 u109 109),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2660,Z6955,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z342 7),Z3859,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1070,(R Z5025 u117 117),Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z6120,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7227,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z518 u27 27),Z4276,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5333 u48 48),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2239,Z6432,Z2239,Z2239⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7508,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z652,Z4688,Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z5713 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6747,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3380,Z7830,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z701 u94 94),Z4748,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1752 100),Z5750,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2535 121),Z6835,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z3729,Z270,Z270⟩,⟨Z909,(R Z4898 u117 117),Z909,Z909⟩,⟨(R (R Z1922 u109 109) u117 117),Z5866,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u100 Z2695 100),Z7052,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z415 65),Z3984,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,(R Z5201 u48 48),Z1108,Z1108⟩,⟨(R u100 Z2073 100),Z6220,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2914,Z7278,Z2914,Z2914⟩⟩,⟨⟨(R u28 Z556 28),Z4412,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5386 u117 117),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2281,Z6524,Z2281,Z2281⟩,⟨(R u62 Z3192 62),Z7642,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨(R u71 Z736 71),(R Z4791 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1794 100),(R Z5783 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2607,Z6893,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z306 7),Z3780,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z973 20),Z4942,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1954,(R Z5996 u95 95),Z1954,Z1954⟩,⟨Z2772,Z7080,Z2772,Z2772⟩⟩,⟨⟨Z462,Z4044,Z462,Z462⟩,⟨(R u7 Z1146 7),Z5263,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2157,Z6288,Z2157,Z2157⟩,⟨(R u121 Z2949 121),Z7303,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z581,(R Z4576 u117 117),Z581,Z581⟩,⟨(R (R Z1496 u94 94) u95 95),Z5410,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2319 u61 61),Z6644,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7725,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3606,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z800 96),Z4854,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1854 100),Z5809,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2644,Z6921,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z329 71),Z3825,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z5005 u48 48),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u7 Z1993 7),Z6056,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2818 126),Z7164,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z486,Z4212,Z486,Z486⟩,⟨(R u96 Z1223 96),(R (R Z5294 u48 48) u117 117),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,Z6376,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7428,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z618,(R Z4640 u109 109),Z618,Z618⟩,⟨(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96),(R (R Z5562 u109 109) u117 117),(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96)⟩,⟨(R Z2396 u109 109),Z6700,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3333,Z7811,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3651,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u65 Z851 65),Z4873,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1870 100),(R (R Z5839 u48 48) u117 117),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2664,Z6988,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z362 71),Z3863,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1075 u117 117),(R Z5037 u48 48),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6144,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R Z2876 u127 127),(R Z7239 u95 95),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4288 u48 48),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u28 Z1299 28),Z5338,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2246,Z6448,Z2246,Z2246⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7543,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z656,Z4700,Z656,Z656⟩,⟨(R u65 Z1704 65),(R Z5721 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,Z6765,Z2488,Z2488⟩,⟨Z3386,Z7837,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z705,Z4773,Z705,Z705⟩,⟨Z1756,Z5759,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6879,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3737,Z289,Z289⟩,⟨(R Z913 u84 84),Z4923,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1926,Z5910,Z1926,Z1926⟩,⟨Z2703,Z7061,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z424 65),Z4012,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1124 u94 94),Z5205,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨Z2925,Z7285,Z2925,Z2925⟩⟩,⟨⟨(R u28 Z560 28),(R Z4526 u48 48),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 (R u20 Z1414 20) 28),(R (R Z5393 u109 109) u117 117),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u100 Z2286 100),(R Z6576 u95 95),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3197 126),Z7676,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z749 71),(R Z4795 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1802,(R Z5791 u109 109),Z1802,Z1802⟩,⟨Z2612,Z6897,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z316 7),Z3786,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4947,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1972,Z6014,Z1972,Z1972⟩,⟨(R u62 Z2781 62),Z7084,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,⟨(R u71 Z1161 71),Z5268,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2167,Z6308,Z2167,Z2167⟩,⟨(R u121 Z2953 121),Z7341,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4595 u48 48),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 Z1509 62),(R Z5534 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2354 62),Z6656,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7731,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3611,Z87,Z87⟩,⟨(R u96 Z804 96),Z4859,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1858 100),(R (R (R Z5819 u48 48) u109 109) u117 117),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2649,Z6932,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z333 71),Z3829,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1038,Z5009,Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z6080,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2830 63),Z7168,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z490,Z4232,Z490,Z490⟩,⟨Z1235,Z5300,Z1235,Z1235⟩,⟨Z2222,Z6396,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7481,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z625,(R (R Z4658 u48 48) u117 117),Z625,Z625⟩,⟨(R u1 Z1663 1),(R Z5573 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2423 u48 48),Z6712,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3352,Z7821,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3670,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z859,(R Z4881 u109 109),Z859,Z859⟩,⟨Z1879,(R Z5844 u48 48),Z1879,Z1879⟩,⟨Z2668,Z7025,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z366 71),Z3874,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1079,(R Z5043 u117 117),Z1079,Z1079⟩,⟨(R (R Z2055 u36 36) u48 48),Z6164,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z2882,Z7244,Z2882,Z2882⟩⟩,⟨⟨(R u91 Z538 91),(R Z4300 u117 117),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1322,(R Z5369 u117 117),Z1322,Z1322⟩,⟨Z2269,Z6468,Z2269,Z2269⟩,⟨Z3071,Z7571,Z3071,Z3071⟩⟩,⟨⟨Z674,(R Z4716 u117 117),Z674,Z674⟩,⟨(R Z1733 u36 36),(R Z5732 u48 48),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2498,Z6802,Z2498,Z2498⟩,⟨Z3413,Z7844,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3428,Z7851,(R u1 Z10 1)⟩,⟨Z680,Z4740,Z680,Z680⟩,⟨(R u100 Z1740 100),(R Z5739 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2504,Z6814,Z2504,Z2504⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3692,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z879 20),(R Z4887 u48 48),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1895,Z5854,Z1895,Z1895⟩,⟨Z2677,Z7033,Z2677,Z2677⟩⟩,⟨⟨Z386,Z3879,Z386,Z386⟩,⟨Z1088,(R Z5052 u117 117),Z1088,Z1088⟩,⟨Z2064,Z6184,Z2064,Z2064⟩,⟨Z2897,(R Z7264 u95 95),Z2897,Z2897⟩⟩,⟨⟨(R u28 Z549 28),(R Z4392 u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u91 Z1381 91),(R Z5375 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2274,Z6488,Z2274,Z2274⟩,⟨Z3118,Z7621,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z716 7),(R Z4780 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u36 36),(R (R Z5770 u48 48) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2582,Z6885,Z2582,Z2582⟩⟩,⟨⟨Z294,Z3755,Z294,Z294⟩,⟨(R Z943 u27 27),Z4931,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1933,Z5956,Z1933,Z1933⟩,⟨Z2729,Z7068,Z2729,Z2729⟩⟩,⟨⟨Z436,(R Z4024 u48 48),Z436,Z436⟩,⟨(R u7 Z1132 7),Z5229,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z6260 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2930,Z7290,Z2930,Z2930⟩⟩,⟨⟨(R u28 Z565 28),Z4544,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1455,(R (R Z5399 u48 48) u117 117),Z1455,Z1455⟩,⟨Z2299,(R Z6596 u95 95),Z2299,Z2299⟩,⟨(R u126 Z3207 126),(R Z7701 u95 95),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z783 u32 32) u48 48),Z4817,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u100 Z1847 100),(R (R Z5798 u48 48) u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2625,Z6911,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z321 71),Z3801,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z983 20),Z4969,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u62 Z2790 62),Z7127,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z479,Z4103,Z479,Z479⟩,⟨Z1182,(R Z5278 u48 48),Z1182,Z1182⟩,⟨Z2186,Z6336,Z2186,Z2186⟩,⟨(R u121 Z2958 121),Z7390,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4616,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1521 u32 32),(R Z5547 u117 117),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u62 Z2368 62),Z6676,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3318,(R Z7787 u95 95),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3635,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z828 1),(R Z4864 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1863 100),(R Z5825 u109 109),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2657,Z6942,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z339 7),Z3839,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1050,Z5018,Z1050,Z1050⟩,⟨(R u71 Z2018 71),Z6104,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2848,Z7186,Z2848,Z2848⟩⟩,⟨⟨(R Z514 u27 27),Z4248,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1271 121),Z5310,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z6420,Z2233,Z2233⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7490,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z649 u109 109),Z4675,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1689 65),Z5584,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6732,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3373,Z7826,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z689,(R Z4744 u48 48),Z689,Z689⟩,⟨Z1746,Z5745,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6822,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,Z3710,Z267,Z267⟩,⟨Z899,(R Z4894 u117 117),Z899,Z899⟩,⟨(R Z1919 u109 109),Z5860,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2687 u36 36),Z7048,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u1 Z398 1),Z3883,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1102,Z5198,Z1102,Z1102⟩,⟨Z2070,Z6208,Z2070,Z2070⟩,⟨Z2910,Z7273,Z2910,Z2910⟩⟩,⟨⟨Z553,Z4404,Z553,Z553⟩,⟨(R (R (R u91 Z1390 91) u92 92) u95 95),Z5380,(R (R (R u91 Z1390 91) u92 92) u95 95),(R (R (R u91 Z1390 91) u92 92) u95 95)⟩,⟨Z2278,Z6512,Z2278,Z2278⟩,⟨(R Z3123 u92 92),Z7631,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z723 7),Z4788,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z5779 u117 117),Z1791,Z1791⟩,⟨Z2599,Z6889,Z2599,Z2599⟩⟩,⟨⟨Z298,Z3775,Z298,Z298⟩,⟨(R Z966 u84 84),Z4935,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,Z5976,Z1949,Z1949⟩,⟨(R Z2741 u61 61),Z7076,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z456,(R Z4035 u117 117),Z456,Z456⟩,⟨(R u7 Z1141 7),Z5233,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u109 109),Z6276,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2946 57),Z7295,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z576,(R Z4564 u48 48),Z576,Z576⟩,⟨(R Z1470 u61 61),Z5405,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2313,Z6628,Z2313,Z2313⟩,⟨(R u63 Z3230 63),Z7716,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z796 96),Z4824,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1851 100),Z5805,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2635,Z6918,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z326 71),Z3808,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z4975 u117 117),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u7 Z1987 7),Z6044,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2813 126),Z7156,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z483,Z4192,Z483,Z483⟩,⟨(R u96 Z1210 96),(R Z5289 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2190,Z6352,Z2190,Z2190⟩,⟨(R u121 Z2962 121),Z7395,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z606,(R Z4630 u109 109),Z606,Z606⟩,⟨(R u96 Z1652 96),(R Z5552 u48 48),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u126 Z2391 126),Z6692,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3325,(R Z7793 u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u65 Z845 65),(R Z4869 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1867 100),(R (R Z5832 u109 109) u117 117),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2661,Z6956,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z343 7),Z3860,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1072 u117 117),(R (R Z5029 u48 48) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),Z6124,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7233,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z519 u27 27),Z4280,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1279 121),Z5335,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z6436,Z2241,Z2241⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7518,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z653,(R Z4695 u117 117),Z653,Z653⟩,⟨(R u65 Z1698 65),Z5714,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z6760,Z2482,Z2482⟩,⟨Z3382,Z7831,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z702 u94 94),Z4749,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1753 100),(R Z5754 u48 48),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2541 121),Z6837,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z271,Z3732,Z271,Z271⟩,⟨Z910,(R Z4899 u117 117),Z910,Z910⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5869 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2697,Z7054,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z418 65),Z3988,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,Z5202,Z1114,Z1114⟩,⟨(R u100 Z2074 100),Z6224,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2917,Z7281,Z2917,Z2917⟩⟩,⟨⟨Z557,Z4416,Z557,Z557⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5387,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u100 Z2282 100),Z6528,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 Z3193 62),Z7671,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z740 71),(R Z4792 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1796 100),(R Z5784 u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2608,Z6894,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z308 7),Z3782,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 (R u20 Z975 20) 28),Z4943,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1957,Z6004,Z1957,Z1957⟩,⟨(R u62 Z2774 62),Z7081,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z467,Z4056,Z467,Z467⟩,⟨(R u7 Z1148 7),(R Z5264 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2159,Z6292,Z2159,Z2159⟩,⟨(R u121 Z2950 121),Z7305,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z583,Z4580,Z583,Z583⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5412 u117 117),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2320 u61 61),Z6645,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7727,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3608,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z801 96),(R Z4855 u117 117),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1855 100),(R Z5811 u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2645,Z6925,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z330 71),Z3826,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z993 20),Z5006,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u7 Z1995 7),Z6060,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z7165,Z2825,Z2825⟩⟩,⟨⟨Z487,Z4216,Z487,Z487⟩,⟨Z1224,(R Z5295 u48 48),Z1224,Z1224⟩,⟨Z2207,Z6380,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7442,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z620,(R Z4644 u109 109),Z620,Z620⟩,⟨(R u96 (R (R Z1656 u94 94) u95 95) 96),(R Z5563 u109 109),(R u96 (R (R Z1656 u94 94) u95 95) 96),(R u96 (R (R Z1656 u94 94) u95 95) 96)⟩,⟨Z2401,Z6704,Z2401,Z2401⟩,⟨Z3335,Z7815,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3661,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u65 Z853 65),Z4874,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5840 u48 48),Z1871,Z1871⟩,⟨Z2665,Z6991,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z3866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1076,(R (R Z5038 u48 48) u117 117),Z1076,Z1076⟩,⟨(R (R Z2052 u36 36) u48 48),Z6148,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7240,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u91 Z529 91),Z4292,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u28 Z1300 28),(R Z5365 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2252,Z6452,Z2252,Z2252⟩,⟨(R u121 Z3058 121),Z7562,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z657,Z4703,Z657,Z657⟩,⟨Z1706,Z5722,Z1706,Z1706⟩,⟨Z2489,Z6793,Z2489,Z2489⟩,⟨Z3388,Z7838,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z707 7),Z4774,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R (R Z5761 u48 48) u109 109),Z1758,Z1758⟩,⟨Z2560,Z6880,Z2560,Z2560⟩⟩,⟨⟨Z290,Z3738,Z290,Z290⟩,⟨(R Z914 u84 84),Z4926,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1927,(R Z5918 u95 95),Z1927,Z1927⟩,⟨(R u100 Z2704 100),Z7062,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u65 Z427 65),Z4016,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1126 u94 94),Z5206,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z6240,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2926,Z7286,Z2926,Z2926⟩⟩,⟨⟨Z561,(R Z4528 u48 48),Z561,Z561⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),(R Z5394 u109 109),(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,⟨Z2287,(R Z6580 u95 95),Z2287,Z2287⟩,⟨(R u126 Z3198 126),Z7680,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3530,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z754 u95 95),Z4796,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1808,(R (R Z5792 u109 109) u117 117),Z1808,Z1808⟩,⟨Z2613,Z6898,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),Z3787,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z4948 u117 117),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1973,Z6016,Z1973,Z1973⟩,⟨(R u62 Z2783 62),Z7094,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,⟨(R u71 Z1165 71),(R Z5270 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2169,(R Z6316 u95 95),Z2169,Z2169⟩,⟨(R u121 Z2954 121),Z7342,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z594,(R Z4596 u48 48),Z594,Z594⟩,⟨(R u62 Z1510 62),Z5537,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2356 62),Z6660,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3304 126),(R Z7771 u95 95),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z806,(R Z4860 u109 109),Z806,Z806⟩,⟨(R u100 Z1859 100),(R (R Z5820 u48 48) u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2651,Z6933,Z2651,Z2651⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨Z1044,Z5010,Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z6084,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2834 63),Z7169,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z491,Z4235,Z491,Z491⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6400,Z2224,Z2224⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7483,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z628,(R (R Z4660 u48 48) u117 117),Z628,Z628⟩,⟨(R u1 Z1666 1),Z5575,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,Z6713,Z2432,Z2432⟩,⟨Z3353,Z7822,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3677,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z864,(R Z4883 u48 48),Z864,Z864⟩,⟨Z1885,(R Z5845 u48 48),Z1885,Z1885⟩,⟨(R u20 Z2670 20),Z7029,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z367 71),Z3875,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1080,Z5044,Z1080,Z1080⟩,⟨(R (R Z2056 u36 36) u48 48),Z6168,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z2884,Z7246,Z2884,Z2884⟩⟩,⟨⟨Z541,Z4304,Z541,Z541⟩,⟨(R (R Z1336 u92 92) u94 94),Z5370,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2270 100),Z6472,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u28 Z3081 28),Z7576,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z675,Z4724,Z675,Z675⟩,⟨(R Z1734 u36 36),(R Z5733 u48 48),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2500,Z6804,Z2500,Z2500⟩,⟨Z3422,Z7845,Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36953 ok36953)
